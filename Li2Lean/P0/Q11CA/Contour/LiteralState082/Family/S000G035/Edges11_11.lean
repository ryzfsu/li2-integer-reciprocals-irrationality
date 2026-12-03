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
def q11EdgeS000G035082F02U : Rat := ((245407146942521838629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082F02LogArgument : Rat := ((60234392157252035768603301960590716599641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082F02AtanArgument : Rat := ((245407146942521838629 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082F02U_exact : q11EdgeS000G035082X + frequencyEdge 2 = q11EdgeS000G035082F02U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 2 + (5 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (245407146942521838629 : Int) * 50037086961665605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G035082X + frequencyEdge 2) = N3.frac (245407146942521838629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082F02U = N3.frac (245407146942521838629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (245407146942521838629 : Int) * 50037086961665605000 = (245407146942521838629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X + frequencyEdge 2) = q11EdgeS000G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082F02LogArgument_exact : q11EdgeS000G035082F02U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082F02LogArgument := by
  have hBridge1 : q11EdgeS000G035082F02U = N3.frac (245407146942521838629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (245407146942521838629 : Int) * (245407146942521838629 : Int) * (2503710071609286086054795840016025000000 : Int) = (60224667770468505809578301960590716599641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082F02U * q11EdgeS000G035082F02U) = N3.frac (60224667770468505809578301960590716599641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02U ^ 2) = (q11EdgeS000G035082F02U * q11EdgeS000G035082F02U) := pow_two q11EdgeS000G035082F02U
  have hBridge8 : (q11EdgeS000G035082F02U ^ 2) = N3.frac (60224667770468505809578301960590716599641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60224667770468505809578301960590716599641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082F02U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082F02LogArgument = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 = (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082F02U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082F02AtanArgument_exact : q11EdgeS000G035082F02U / q11EdgeS000G035082Y = q11EdgeS000G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G035082F02U = N3.frac (245407146942521838629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (245407146942521838629 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (245407146942521838629 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082F02U / q11EdgeS000G035082Y) = N3.frac (245407146942521838629) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082F02AtanArgument = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245407146942521838629 : Int) * 3118394905000000000 = (245407146942521838629 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082F02U / q11EdgeS000G035082Y) = q11EdgeS000G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082F02LogK : Int := 5
def q11EdgeS000G035082F02LogDown : Rat := ((413314220913 : Rat) / 549755813888)
def q11EdgeS000G035082F02LogUp : Rat := ((826628441827 : Rat) / 1099511627776)
def q11EdgeS000G035082F02LogY : Rat := ((-136441592975 : Rat) / 963070034801)
theorem q11EdgeS000G035082F02LogK_exact : logRed q11EdgeS000G035082F02LogArgument = q11EdgeS000G035082F02LogK := by
  have hBridge1 : q11EdgeS000G035082F02LogArgument = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-48535687189658680394774828859442054039 : Int) * 60234392157252035768603301960590716599641 + (1167674184385292303883610861605193154346 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082F02LogArgument.num = (60234392157252035768603301960590716599641 : Int) ∧ q11EdgeS000G035082F02LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-48535687189658680394774828859442054039) (1167674184385292303883610861605193154346) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 60234392157252035768603301960590716599641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (60234392157252035768603301960590716599641 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 60234392157252035768603301960590716599641 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80118722291497154753753466880512800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60234392157252035768603301960590716599641 : Int) * 1 * (80118722291497154753753466880512800000000 : Int) = (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082F02LogArgument / pow2z (5 : Int)) = N3.frac (60234392157252035768603301960590716599641) (80118722291497154753753466880512800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80118722291497154753753466880512800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80118722291497154753753466880512799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (60234392157252035768603301960590716599641 : Int) * 3 ≤ (4 : Int) * 80118722291497154753753466880512800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139771712694232511709203961640279050201077 rfl
  have hBridge42 : (q11EdgeS000G035082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80118722291497154753753466880512800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80118722291497154753753466880512799999999 rfl
  have hInt45 : (2 : Int) * 80118722291497154753753466880512800000000 ≤ (60234392157252035768603301960590716599641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20465731888761797798302972120746549798923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082F02LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 130 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 60234392157252035768603301960590716599641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082F02LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G035082F02LogDown_exact : rdn (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK) = q11EdgeS000G035082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogArgument = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80118722291497154753753466880512800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60234392157252035768603301960590716599641 : Int) * 1 * (80118722291497154753753466880512800000000 : Int) = (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK) = N3.frac (60234392157252035768603301960590716599641) (80118722291497154753753466880512800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80118722291497154753753466880512800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826628441826 : Int) * 80118722291497154753753466880512800000000 ≤ (60234392157252035768603301960590716599641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7808808219174760313758223137206807228416 rfl
  have hInt18 : (60234392157252035768603301960590716599641 : Int) * 1099511627776 < ((826628441826 : Int)+1) * 80118722291497154753753466880512800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72309914072322394439995243743305992771583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK)) = N3.frac (826628441826) 1099511627776 := root129_rdn_cert (826628441826 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F02LogDown = N3.frac (413314220913) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826628441826 : Int) * 549755813888 = (413314220913 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK)) = q11EdgeS000G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F02LogUp_exact : rup (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK) = q11EdgeS000G035082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogArgument = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80118722291497154753753466880512800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60234392157252035768603301960590716599641 : Int) * 1 * (80118722291497154753753466880512800000000 : Int) = (60234392157252035768603301960590716599641 : Int) * 2503710071609286086054795840016025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK) = N3.frac (60234392157252035768603301960590716599641) (80118722291497154753753466880512800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80118722291497154753753466880512800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826628441827 : Int)-1) * 80118722291497154753753466880512800000000 < (60234392157252035768603301960590716599641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7808808219174760313758223137206807228415 rfl
  have hInt18 : (60234392157252035768603301960590716599641 : Int) * 1099511627776 ≤ (826628441827 : Int) * 80118722291497154753753466880512800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72309914072322394439995243743305992771584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK)) = N3.frac (826628441827) 1099511627776 := root129_rup_cert (826628441827 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F02LogUp = N3.frac (826628441827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826628441827 : Int) * 1099511627776 = (826628441827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082F02LogArgument / pow2z q11EdgeS000G035082F02LogK)) = q11EdgeS000G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F02LogY_exact : logCoordinate q11EdgeS000G035082F02LogDown = q11EdgeS000G035082F02LogY := by
  have hBridge1 : q11EdgeS000G035082F02LogDown = N3.frac (413314220913) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413314220913 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136441592975 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082F02LogDown - (1 : Rat)) = N3.frac (-136441592975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413314220913 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963070034801 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082F02LogDown + (1 : Rat)) = N3.frac (963070034801) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136441592975 : Int) * 549755813888 * (963070034801 : Int) = (-136441592975 : Int) * 549755813888 * (963070034801 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082F02LogDown - (1 : Rat)) / (q11EdgeS000G035082F02LogDown + (1 : Rat))) = N3.frac (-136441592975) (963070034801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082F02LogDown = ((q11EdgeS000G035082F02LogDown - (1 : Rat)) / (q11EdgeS000G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082F02LogDown = N3.frac (-136441592975) (963070034801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt23 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136441592975 : Int) * 963070034801 = (-136441592975 : Int) * 963070034801 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082F02LogDown = q11EdgeS000G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082F02LogH0 : Rat := ((68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724 : Rat) / 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099)
def q11EdgeS000G035082F02LogH1 : Rat := ((24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233 : Rat) / 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699)
def q11EdgeS000G035082F02LogH2 : Rat := ((80142327877040640690618753480809305477078882096932773685710913292307499424 : Rat) / 394959369465834869233032726468889665573353526329215066814638171890775356495)
def q11EdgeS000G035082F02LogH3 : Rat := ((12359636139802443363967463719890101636229267164057 : Rat) / 85166083485278128860351416549378352553041523540899)
def q11EdgeS000G035082F02LogH4 : Rat := ((10370089585889592986361236 : Rat) / 91822885301228335759850499)
def q11EdgeS000G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F02LogP1 : Rat := ((18616308293555569350625 : Rat) / 927503891931599351109601)
def q11EdgeS000G035082F02LogP2 : Rat := ((346566934480705874468062281769603884187890625 : Rat) / 860263469548263927882337540902811641949914379201)
def q11EdgeS000G035082F02LogP3 : Rat := ((6451796896645294386091147504017823633716834418166197225019775390625 : Rat) / 797897716092595695420268134280585182976471770362050640029572064425808801)
def q11EdgeS000G035082F02LogP4 : Rat := ((120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625 : Rat) / 740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401)
def q11EdgeS000G035082F02LogP5 : Rat := ((2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625 : Rat) / 686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001)
def q11EdgeS000G035082F02LogP6 : Rat := ((41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625 : Rat) / 636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601)
theorem q11EdgeS000G035082F02LogH6_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 6 0 = q11EdgeS000G035082F02LogH6 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082F02LogH5_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 5 1 = q11EdgeS000G035082F02LogH5 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927503891931599351109601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH6)) = q11EdgeS000G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 5 0 q11EdgeS000G035082F02LogH6 q11EdgeS000G035082F02LogH5 q11EdgeS000G035082F02LogH6_exact hBridge32
theorem q11EdgeS000G035082F02LogH4_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 4 2 = q11EdgeS000G035082F02LogH4 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH4 = N3.frac (10370089585889592986361236) (91822885301228335759850499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10202542811247592862205611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (1 : Int) * (10202542811247592862205611 : Int) = (18616308293555569350625 : Int) * 927503891931599351109601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH5) = N3.frac (18616308293555569350625) (10202542811247592862205611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10202542811247592862205611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91822885301228335759850499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10202542811247592862205611 + (18616308293555569350625 : Int) * 9) * (91822885301228335759850499 : Int) = (10370089585889592986361236 : Int) * 9 * 10202542811247592862205611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH5)) = N3.frac (10370089585889592986361236) (91822885301228335759850499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91822885301228335759850499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91822885301228335759850499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10370089585889592986361236 : Int) * 91822885301228335759850499 = (10370089585889592986361236 : Int) * 91822885301228335759850499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH5)) = q11EdgeS000G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 4 1 q11EdgeS000G035082F02LogH5 q11EdgeS000G035082F02LogH4 q11EdgeS000G035082F02LogH5_exact hBridge32
theorem q11EdgeS000G035082F02LogH3_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 3 3 = q11EdgeS000G035082F02LogH3 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH3 = N3.frac (12359636139802443363967463719890101636229267164057) (85166083485278128860351416549378352553041523540899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH4 = N3.frac (10370089585889592986361236) (91822885301228335759850499) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91822885301228335759850499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (10370089585889592986361236 : Int) * (85166083485278128860351416549378352553041523540899 : Int) = (193052784762710669631547069978908414366192372500 : Int) * 927503891931599351109601 * 91822885301228335759850499 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH4) = N3.frac (193052784762710669631547069978908414366192372500) (85166083485278128860351416549378352553041523540899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85166083485278128860351416549378352553041523540899 + (193052784762710669631547069978908414366192372500 : Int) * 7) * (85166083485278128860351416549378352553041523540899 : Int) = (12359636139802443363967463719890101636229267164057 : Int) * 7 * 85166083485278128860351416549378352553041523540899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH4)) = N3.frac (12359636139802443363967463719890101636229267164057) (85166083485278128860351416549378352553041523540899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12359636139802443363967463719890101636229267164057 : Int) * 85166083485278128860351416549378352553041523540899 = (12359636139802443363967463719890101636229267164057 : Int) * 85166083485278128860351416549378352553041523540899 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH4)) = q11EdgeS000G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 3 2 q11EdgeS000G035082F02LogH4 q11EdgeS000G035082F02LogH3 q11EdgeS000G035082F02LogH4_exact hBridge32
theorem q11EdgeS000G035082F02LogH2_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 2 4 = q11EdgeS000G035082F02LogH2 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH2 = N3.frac (80142327877040640690618753480809305477078882096932773685710913292307499424) (394959369465834869233032726468889665573353526329215066814638171890775356495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH3 = N3.frac (12359636139802443363967463719890101636229267164057) (85166083485278128860351416549378352553041523540899) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85166083485278128860351416549378352553041523540899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78991873893166973846606545293777933114670705265843013362927634378155071299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (12359636139802443363967463719890101636229267164057 : Int) * (78991873893166973846606545293777933114670705265843013362927634378155071299 : Int) = (230090796774733368802441637406274472481635366217952064556655782830485625 : Int) * 927503891931599351109601 * 85166083485278128860351416549378352553041523540899 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH3) = N3.frac (230090796774733368802441637406274472481635366217952064556655782830485625) (78991873893166973846606545293777933114670705265843013362927634378155071299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78991873893166973846606545293777933114670705265843013362927634378155071299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (394959369465834869233032726468889665573353526329215066814638171890775356495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78991873893166973846606545293777933114670705265843013362927634378155071299 + (230090796774733368802441637406274472481635366217952064556655782830485625 : Int) * 5) * (394959369465834869233032726468889665573353526329215066814638171890775356495 : Int) = (80142327877040640690618753480809305477078882096932773685710913292307499424 : Int) * 5 * 78991873893166973846606545293777933114670705265843013362927634378155071299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH3)) = N3.frac (80142327877040640690618753480809305477078882096932773685710913292307499424) (394959369465834869233032726468889665573353526329215066814638171890775356495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (394959369465834869233032726468889665573353526329215066814638171890775356495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (394959369465834869233032726468889665573353526329215066814638171890775356495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80142327877040640690618753480809305477078882096932773685710913292307499424 : Int) * 394959369465834869233032726468889665573353526329215066814638171890775356495 = (80142327877040640690618753480809305477078882096932773685710913292307499424 : Int) * 394959369465834869233032726468889665573353526329215066814638171890775356495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH3)) = q11EdgeS000G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 2 3 q11EdgeS000G035082F02LogH3 q11EdgeS000G035082F02LogH2 q11EdgeS000G035082F02LogH3_exact hBridge32
theorem q11EdgeS000G035082F02LogH1_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 1 5 = q11EdgeS000G035082F02LogH1 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH1 = N3.frac (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233) (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH2 = N3.frac (80142327877040640690618753480809305477078882096932773685710913292307499424) (394959369465834869233032726468889665573353526329215066814638171890775356495) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394959369465834869233032726468889665573353526329215066814638171890775356495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (80142327877040640690618753480809305477078882096932773685710913292307499424 : Int) * (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) = (298390856624440276928604490264266780461058819687931358995457226021007706914477376298961848308000 : Int) * 927503891931599351109601 * 394959369465834869233032726468889665573353526329215066814638171890775356495 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH2) = N3.frac (298390856624440276928604490264266780461058819687931358995457226021007706914477376298961848308000) (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 + (298390856624440276928604490264266780461058819687931358995457226021007706914477376298961848308000 : Int) * 3) * (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) = (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233 : Int) * 3 * 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH2)) = N3.frac (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233) (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233 : Int) * 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 = (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233 : Int) * 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH2)) = q11EdgeS000G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 1 4 q11EdgeS000G035082F02LogH2 q11EdgeS000G035082F02LogH1 q11EdgeS000G035082F02LogH2_exact hBridge32
theorem q11EdgeS000G035082F02LogH0_exact : hsum (q11EdgeS000G035082F02LogY ^ 2) 0 6 = q11EdgeS000G035082F02LogH0 := by
  have hBridge1 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt2 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge6 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge8 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F02LogH0 = N3.frac (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724) (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F02LogH1 = N3.frac (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233) (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699) := rfl
  have hInt19 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18616308293555569350625 : Int) * (24720147678918595282671468639179065347925185191779790405979801799952196302064380397628062154455233 : Int) * (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) = (460197890252970703026038445805469635095652321197732142392723585282795202624550705671850365179957602776575101248443070625 : Int) * 927503891931599351109601 * 73265270466882465017228592446744395702392379116275577140953033721793565785449709063987300918441699 := rfl
  have hBridge23 : ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH1) = N3.frac (460197890252970703026038445805469635095652321197732142392723585282795202624550705671850365179957602776575101248443070625) (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 + (460197890252970703026038445805469635095652321197732142392723585282795202624550705671850365179957602776575101248443070625 : Int) * 1) * (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) = (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724 : Int) * 1 * 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH1)) = N3.frac (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724) (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724 : Int) * 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 = (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724 : Int) * 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F02LogY ^ 2) * q11EdgeS000G035082F02LogH1)) = q11EdgeS000G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 0 5 q11EdgeS000G035082F02LogH1 q11EdgeS000G035082F02LogH0 q11EdgeS000G035082F02LogH1_exact hBridge32
theorem q11EdgeS000G035082F02LogP0_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F02LogP0 := by
  have hBridge1 : q11EdgeS000G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082F02LogP1_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F02LogP1 := by
  have hBridge1 : q11EdgeS000G035082F02LogP1 = N3.frac (18616308293555569350625) (927503891931599351109601) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18616308293555569350625 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 1 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP0 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18616308293555569350625 : Int) * 927503891931599351109601 = (18616308293555569350625 : Int) * 927503891931599351109601 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP0 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 0 q11EdgeS000G035082F02LogP0 q11EdgeS000G035082F02LogP1 q11EdgeS000G035082F02LogP0_exact hBridge19
theorem q11EdgeS000G035082F02LogP2_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F02LogP2 := by
  have hBridge1 : q11EdgeS000G035082F02LogP2 = N3.frac (346566934480705874468062281769603884187890625) (860263469548263927882337540902811641949914379201) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP1 = N3.frac (18616308293555569350625) (927503891931599351109601) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (860263469548263927882337540902811641949914379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18616308293555569350625 : Int) * (18616308293555569350625 : Int) * (860263469548263927882337540902811641949914379201 : Int) = (346566934480705874468062281769603884187890625 : Int) * 927503891931599351109601 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP1 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (346566934480705874468062281769603884187890625) (860263469548263927882337540902811641949914379201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (860263469548263927882337540902811641949914379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (860263469548263927882337540902811641949914379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (346566934480705874468062281769603884187890625 : Int) * 860263469548263927882337540902811641949914379201 = (346566934480705874468062281769603884187890625 : Int) * 860263469548263927882337540902811641949914379201 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP1 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 1 q11EdgeS000G035082F02LogP1 q11EdgeS000G035082F02LogP2 q11EdgeS000G035082F02LogP1_exact hBridge19
theorem q11EdgeS000G035082F02LogP3_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F02LogP3 := by
  have hBridge1 : q11EdgeS000G035082F02LogP3 = N3.frac (6451796896645294386091147504017823633716834418166197225019775390625) (797897716092595695420268134280585182976471770362050640029572064425808801) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP2 = N3.frac (346566934480705874468062281769603884187890625) (860263469548263927882337540902811641949914379201) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (860263469548263927882337540902811641949914379201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797897716092595695420268134280585182976471770362050640029572064425808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (346566934480705874468062281769603884187890625 : Int) * (18616308293555569350625 : Int) * (797897716092595695420268134280585182976471770362050640029572064425808801 : Int) = (6451796896645294386091147504017823633716834418166197225019775390625 : Int) * 860263469548263927882337540902811641949914379201 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP2 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (6451796896645294386091147504017823633716834418166197225019775390625) (797897716092595695420268134280585182976471770362050640029572064425808801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797897716092595695420268134280585182976471770362050640029572064425808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797897716092595695420268134280585182976471770362050640029572064425808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6451796896645294386091147504017823633716834418166197225019775390625 : Int) * 797897716092595695420268134280585182976471770362050640029572064425808801 = (6451796896645294386091147504017823633716834418166197225019775390625 : Int) * 797897716092595695420268134280585182976471770362050640029572064425808801 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP2 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 2 q11EdgeS000G035082F02LogP2 q11EdgeS000G035082F02LogP3 q11EdgeS000G035082F02LogP2_exact hBridge19
theorem q11EdgeS000G035082F02LogP4_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F02LogP4 := by
  have hBridge1 : q11EdgeS000G035082F02LogP4 = N3.frac (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625) (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP3 = N3.frac (6451796896645294386091147504017823633716834418166197225019775390625) (797897716092595695420268134280585182976471770362050640029572064425808801) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (797897716092595695420268134280585182976471770362050640029572064425808801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6451796896645294386091147504017823633716834418166197225019775390625 : Int) * (18616308293555569350625 : Int) * (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 : Int) = (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625 : Int) * 797897716092595695420268134280585182976471770362050640029572064425808801 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP3 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625) (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625 : Int) * 740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 = (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625 : Int) * 740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP3 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 3 q11EdgeS000G035082F02LogP3 q11EdgeS000G035082F02LogP4 q11EdgeS000G035082F02LogP3_exact hBridge19
theorem q11EdgeS000G035082F02LogP5_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F02LogP5 := by
  have hBridge1 : q11EdgeS000G035082F02LogP5 = N3.frac (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625) (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP4 = N3.frac (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625) (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120108640075353878371448589575975877783042370847225046805240475589119415569677886962890625 : Int) * (18616308293555569350625 : Int) * (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 : Int) = (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625 : Int) * 740053237039216818355844368148933289923155344608844213544980138603975411974239485494821221398401 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP4 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625) (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625 : Int) * 686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 = (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625 : Int) * 686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP4 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 4 q11EdgeS000G035082F02LogP4 q11EdgeS000G035082F02LogP5 q11EdgeS000G035082F02LogP4_exact hBridge19
theorem q11EdgeS000G035082F02LogP6_exact : (q11EdgeS000G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F02LogP6 := by
  have hBridge1 : q11EdgeS000G035082F02LogP6 = N3.frac (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625) (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601) := rfl
  have hBridge2 : q11EdgeS000G035082F02LogP5 = N3.frac (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625) (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001) := rfl
  have hBridge3 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hInt4 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge8 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge10 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge9.trans hBridge8
  have hInt11 : (686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2235979472362491230007227917820294012591703205694166289486164671905810518507121004429602783539848423004150390625 : Int) * (18616308293555569350625 : Int) * (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 : Int) = (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625 : Int) * 686402257590452034029979998409896796836327895950346477494452349195989343754532022548578185729727374243786584724237148001 * 927503891931599351109601 := rfl
  have hBridge15 : (q11EdgeS000G035082F02LogP5 * (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625) (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625 : Int) * 636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 = (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625 : Int) * 636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 := rfl
  have hBridge19 : (q11EdgeS000G035082F02LogP5 * (q11EdgeS000G035082F02LogY ^ 2)) = q11EdgeS000G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02LogY ^ 2) 5 q11EdgeS000G035082F02LogP5 q11EdgeS000G035082F02LogP6 q11EdgeS000G035082F02LogP5_exact hBridge19
def q11EdgeS000G035082F02LogPositive : QI := ⟨((3496963556605 : Rat) / 1099511627776), ((3496963556649 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F02LogPositive_exact : logPos q11EdgeS000G035082F02LogArgument q11EdgeS000G035082F02LogK = q11EdgeS000G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082F02LogArgument q11EdgeS000G035082F02LogK q11EdgeS000G035082F02LogDown q11EdgeS000G035082F02LogUp q11EdgeS000G035082F02LogY q11EdgeS000G035082F02LogH0 q11EdgeS000G035082F02LogP6 q11EdgeS000G035082F02LogPositive
    q11EdgeS000G035082F02LogDown_exact q11EdgeS000G035082F02LogUp_exact q11EdgeS000G035082F02LogY_exact q11EdgeS000G035082F02LogH0_exact q11EdgeS000G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02LogDown = N3.frac (413314220913) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082F02LogUp = N3.frac (826628441827) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F02LogY = N3.frac (-136441592975) (963070034801) := rfl
  have hBridge7 : q11EdgeS000G035082F02LogH0 = N3.frac (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724) (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099) := rfl
  have hBridge8 : q11EdgeS000G035082F02LogP6 = N3.frac (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625) (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413314220913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413314220912 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963070034801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963070034800 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136441592975 : Int) * 1 < (0 : Int) * 963070034801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136441592974 rfl
  have hBridge16 : q11EdgeS000G035082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082F02LogY) = N3.frac (136441592975) (963070034801) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136441592975) (963070034801))
  have hInt18 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136441592975 : Int) * (68414021391707722071994058288385252521892114020282033414343506155685740234323220937981090752422967652911446988947920722724 : Int) * (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) = (-9334518060510328055111436947602285794584596098017612097825206193728480751063110035811013702688631047540134723784321522722475841263900 : Int) * 963070034801 * 67953823501454751368968019842579782886796461699084301271950782570402945031698670232309240387243010050134871887699477652099 := rfl
  have hBridge22 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0) = N3.frac (-9334518060510328055111436947602285794584596098017612097825206193728480751063110035811013702688631047540134723784321522722475841263900) (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9334518060510328055111436947602285794584596098017612097825206193728480751063110035811013702688631047540134723784321522722475841263900 : Int) * (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) = (-18669036121020656110222873895204571589169192196035224195650412387456961502126220071622027405377262095080269447568643045444951682527800 : Int) * 1 * 65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) = N3.frac (-18669036121020656110222873895204571589169192196035224195650412387456961502126220071622027405377262095080269447568643045444951682527800) (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (613129644037296046792696469534919227222029891033720969458904064447635088566891022062947125639069654634592699683855282561885436896629850909735760173283572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136441592975 : Int) * (41625683195561851450794586923721435038668962421181140839932564858164358742263274065248599794778016260113062917590723097324371337890625 : Int) * (613129644037296046792696469534919227222029891033720969458904064447635088566891022062947125639069654634592699683855282561885436896629850909735760173283572401 : Int) = (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 963070034801 * 636640765345780443783101171710483506417491339361214520594845165176392676818143516166773567361856081982243440891940664833769466411183663009057601 := rfl
  have hBridge32 : ((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) = N3.frac (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375) (613129644037296046792696469534919227222029891033720969458904064447635088566891022062947125639069654634592699683855282561885436896629850909735760173283572401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963070034801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136441592975 : Int) * (-136441592975 : Int) * (927503891931599351109601 : Int) = (18616308293555569350625 : Int) * 963070034801 * 963070034801 := rfl
  have hBridge37 : (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) = N3.frac (18616308293555569350625) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082F02LogY ^ 2) = (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogY) := pow_two q11EdgeS000G035082F02LogY
  have hBridge39 : (q11EdgeS000G035082F02LogY ^ 2) = N3.frac (18616308293555569350625) (927503891931599351109601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927503891931599351109601 - (18616308293555569350625 : Int) * 1) * (927503891931599351109601 : Int) = (908887583638043781758976 : Int) * 1 * 927503891931599351109601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2)) = N3.frac (908887583638043781758976) (927503891931599351109601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (613129644037296046792696469534919227222029891033720969458904064447635088566891022062947125639069654634592699683855282561885436896629850909735760173283572401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927503891931599351109601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (600823269286085781840125322820267316026297108203112167816411409879788970425114426505041422204272434436142838927078030783467774744091228712854890314544971776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (908887583638043781758976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 927503891931599351109601 * (600823269286085781840125322820267316026297108203112167816411409879788970425114426505041422204272434436142838927078030783467774744091228712854890314544971776 : Int) = (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 613129644037296046792696469534919227222029891033720969458904064447635088566891022062947125639069654634592699683855282561885436896629850909735760173283572401 * (908887583638043781758976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))) = N3.frac (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375) (600823269286085781840125322820267316026297108203112167816411409879788970425114426505041422204272434436142838927078030783467774744091228712854890314544971776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (600823269286085781840125322820267316026297108203112167816411409879788970425114426505041422204272434436142838927078030783467774744091228712854890314544971776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * (300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 : Int) = (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 1 * 600823269286085781840125322820267316026297108203112167816411409879788970425114426505041422204272434436142838927078030783467774744091228712854890314544971776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2)))) = N3.frac (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375) (300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G035082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G035082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G035082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826628441827 : Int) * 549755813888 - (413314220913 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826628441826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413314220913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (826628441826 : Int) = (1 : Int) * 1099511627776 * (413314220913 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) / q11EdgeS000G035082F02LogDown) = N3.frac (1) (826628441826) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18669036121020656110222873895204571589169192196035224195650412387456961502126220071622027405377262095080269447568643045444951682527800 : Int) * 300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 - (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299) * (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) = (-257091744394096333170801091001129988852464648536129225899356177438086510910533828996115838814035783112632254296121118060085955562979336454614516823803858925 : Int) * 65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 * 300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) = N3.frac (-257091744394096333170801091001129988852464648536129225899356177438086510910533828996115838814035783112632254296121118060085955562979336454614516823803858925) (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-257091744394096333170801091001129988852464648536129225899356177438086510910533828996115838814035783112632254296121118060085955562979336454614516823803858925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) * (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Int) = (273356477642950749342299996875224546395864214853755397835218053705625375661545706650609373082546216868903203573030515771294058458635849505732356868975800406203369395738019 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogK : Rat) * L2.lo)) = N3.frac (273356477642950749342299996875224546395864214853755397835218053705625375661545706650609373082546216868903203573030515771294058458635849505732356868975800406203369395738019) (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18669036121020656110222873895204571589169192196035224195650412387456961502126220071622027405377262095080269447568643045444951682527800 : Int) * 300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 + (5679474523875147462086728269379657411828973956436367737228228640825450041163768570301523045387770625040278258082479408481063185632228851318359375 : Int) * 65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299) * (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) = (-257091744360019486027550206228609619236186704065155382160737971014717139065581128749133227392226644840305630545879448511591079112092957340821143715893702675 : Int) * 65444291164407039075038833261249370046406092611940781615810408735237148504270928388775482894336000405427383823630412506236505700697299 * 300411634643042890920062661410133658013148554101556083908205704939894485212557213252520711102136217218071419463539015391733887372045614356427445157272485888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) = N3.frac (-257091744360019486027550206228609619236186704065155382160737971014717139065581128749133227392226644840305630545879448511591079112092957340821143715893702675) (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826628441826 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-257091744360019486027550206228609619236186704065155382160737971014717139065581128749133227392226644840305630545879448511591079112092957340821143715893702675 : Int) * 826628441826 + (1 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) * (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) = (-257091744358929232101689241410924340676042944284501161864579201070945662732764697134567839935243959080236663581993859742911003267417950550902840826776481811 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 * 826628441826 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) / q11EdgeS000G035082F02LogDown)) = N3.frac (-257091744358929232101689241410924340676042944284501161864579201070945662732764697134567839935243959080236663581993859742911003267417950550902840826776481811) (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-257091744358929232101689241410924340676042944284501161864579201070945662732764697134567839935243959080236663581993859742911003267417950550902840826776481811 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664) * (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Int) = (273356477646304545449937213835163672557460765239495684557875658369346859792061016693529143910505294916768441894397712958283463479112617153913097636226630229634995875588701 : Int) * 901234903929128672760187984230400974039445662304668251724617114819683455637671639757562133306408651654214258390617046175201662116136843069282335471817457664 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) / q11EdgeS000G035082F02LogDown)) + ((q11EdgeS000G035082F02LogK : Rat) * L2.hi)) = N3.frac (273356477646304545449937213835163672557460765239495684557875658369346859792061016693529143910505294916768441894397712958283463479112617153913097636226630229634995875588701) (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496963556605 : Int) * 85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 ≤ (273356477642950749342299996875224546395864214853755397835218053705625375661545706650609373082546216868903203573030515771294058458635849505732356868975800406203369395738019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77796480057504285445272410157582844462837168082465151836407214584092070256893858324713174418126502165936174969442296265729763616144020983060289012476692403730787539615744 rfl
  have hInt115 : (273356477642950749342299996875224546395864214853755397835218053705625375661545706650609373082546216868903203573030515771294058458635849505732356868975800406203369395738019 : Int) * 1099511627776 < ((3496963556605 : Int)+1) * 85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8151978035102132473904452962534435928803081389644476051758937875976008321833066548406383277873468427918181642822055214296640012790538178057487426409707596269212460384255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogK : Rat) * L2.lo))) = N3.frac (3496963556605) 1099511627776 := root129_rdn_cert (3496963556605 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496963556649 : Int)-1) * 85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 < (273356477646304545449937213835163672557460765239495684557875658369346859792061016693529143910505294916768441894397712958283463479112617153913097636226630229634995875588701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69550599612437639821810083800589721234009793991974317158760769046605270351673735602737349814664395242819621519564145554751816014099543108438953788435789503579018783358975 rfl
  have hInt119 : (273356477646304545449937213835163672557460765239495684557875658369346859792061016693529143910505294916768441894397712958283463479112617153913097636226630229634995875588701 : Int) * 1099511627776 ≤ (3496963556649 : Int) * 85948458092606417919176863120117280391640249472109627888166152460068078578726924873119557695999970593854356612264351480026403628934559161117776438886400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16397858480168778097366779319527559157630455480135310729405383413462808227053189270382207881335575351034735092700205925274587614835016052678822650450610496420981216641024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) / q11EdgeS000G035082F02LogDown)) + ((q11EdgeS000G035082F02LogK : Rat) * L2.hi))) = N3.frac (3496963556649) 1099511627776 := root129_rup_cert (3496963556649 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082F02LogPositive.lo = N3.frac (3496963556605) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082F02LogPositive.hi = N3.frac (3496963556649) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496963556605 : Int) * 1099511627776 = (3496963556605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogK : Rat) * L2.lo))) = q11EdgeS000G035082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496963556649 : Int) * 1099511627776 = (3496963556649 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082F02LogY * q11EdgeS000G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082F02LogY) * q11EdgeS000G035082F02LogP6) / ((1 : Rat) - (q11EdgeS000G035082F02LogY ^ 2))))) + ((q11EdgeS000G035082F02LogUp - q11EdgeS000G035082F02LogDown) / q11EdgeS000G035082F02LogDown)) + ((q11EdgeS000G035082F02LogK : Rat) * L2.hi))) = q11EdgeS000G035082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082F02LogValue : QI := ⟨((3496963556605 : Rat) / 1099511627776), ((3496963556649 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F02LogValue_exact : logI q11EdgeS000G035082F02LogArgument = q11EdgeS000G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082F02LogArgument q11EdgeS000G035082F02LogK q11EdgeS000G035082F02LogPositive q11EdgeS000G035082F02LogValue q11EdgeS000G035082F02LogK_exact q11EdgeS000G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02LogArgument = N3.frac (60234392157252035768603301960590716599641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (60234392157252035768603301960590716599641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60234392157252035768603301960590716599640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F02LogPositive.lo = N3.frac (3496963556605) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082F02LogPositive.hi = N3.frac (3496963556649) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082F02LogValue.lo = N3.frac (3496963556605) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082F02LogValue.hi = N3.frac (3496963556649) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496963556605 : Int) * 1099511627776 = (3496963556605 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082F02LogPositive.lo = q11EdgeS000G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496963556649 : Int) * 1099511627776 = (3496963556649 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082F02LogPositive.hi = q11EdgeS000G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082F02AtanMagnitude : Rat := ((245407146942521838629 : Rat) / 3118394905000000000)
def q11EdgeS000G035082F02AtanReduced : Rat := ((3118394905000000000 : Rat) / 245407146942521838629)
def q11EdgeS000G035082F02AtanRatio : Rat := ((3118394905000000000 : Rat) / 245407146942521838629)
def q11EdgeS000G035082F02AtanDown : Rat := ((6985761215 : Rat) / 549755813888)
def q11EdgeS000G035082F02AtanUp : Rat := ((13971522431 : Rat) / 1099511627776)
def q11EdgeS000G035082F02AtanIndex : Nat := 0
theorem q11EdgeS000G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082F02AtanArgument = q11EdgeS000G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082F02AtanArgument = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (245407146942521838629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245407146942521838629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082F02AtanMagnitude = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (245407146942521838629 : Int) * 3118394905000000000 = (245407146942521838629 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082F02AtanArgument = q11EdgeS000G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082F02AtanMagnitude = q11EdgeS000G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G035082F02AtanMagnitude = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (245407146942521838629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242288752037521838628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (245407146942521838629 : Int) = (3118394905000000000 : Int) * 1 * (245407146942521838629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082F02AtanMagnitude) = N3.frac (3118394905000000000) (245407146942521838629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082F02AtanReduced = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hInt14 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 245407146942521838629 = (3118394905000000000 : Int) * 245407146942521838629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082F02AtanMagnitude) = q11EdgeS000G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082F02AtanIndex_exact : atIdx q11EdgeS000G035082F02AtanReduced = q11EdgeS000G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G035082F02AtanReduced = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (245407146942521838629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245407146942521838628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 245407146942521838629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220459987702521838628 rfl
  have hBridge13 : q11EdgeS000G035082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082F02AtanIndex]
theorem q11EdgeS000G035082F02AtanRatio_exact : (q11EdgeS000G035082F02AtanReduced - (q11EdgeS000G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082F02AtanReduced * ((q11EdgeS000G035082F02AtanIndex : Rat) / 4)) = q11EdgeS000G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G035082F02AtanReduced = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 245407146942521838629) * (245407146942521838629 : Int) = (3118394905000000000 : Int) * 245407146942521838629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082F02AtanReduced - ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (245407146942521838629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 245407146942521838629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082F02AtanReduced * ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082F02AtanReduced * ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (245407146942521838629 : Int) = (3118394905000000000 : Int) * 245407146942521838629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F02AtanReduced - ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F02AtanReduced * ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (245407146942521838629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082F02AtanRatio = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hInt35 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (245407146942521838629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 245407146942521838629 = (3118394905000000000 : Int) * 245407146942521838629 := rfl
  have hBridge38 : ((q11EdgeS000G035082F02AtanReduced - ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F02AtanReduced * ((q11EdgeS000G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082F02AtanDown_exact : rdn q11EdgeS000G035082F02AtanRatio = q11EdgeS000G035082F02AtanDown := by
  have hBridge1 : q11EdgeS000G035082F02AtanRatio = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hInt2 : 0 < (245407146942521838629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13971522430 : Int) * 245407146942521838629 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55185092110086051530 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((13971522430 : Int)+1) * 245407146942521838629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190222054832435787098 rfl
  have hBridge5 : (rdn q11EdgeS000G035082F02AtanRatio) = N3.frac (13971522430) 1099511627776 := root129_rdn_cert (13971522430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13971522430 : Int) * 549755813888 = (6985761215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082F02AtanRatio) = q11EdgeS000G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082F02AtanUp_exact : rup q11EdgeS000G035082F02AtanRatio = q11EdgeS000G035082F02AtanUp := by
  have hBridge1 : q11EdgeS000G035082F02AtanRatio = N3.frac (3118394905000000000) (245407146942521838629) := rfl
  have hInt2 : 0 < (245407146942521838629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13971522431 : Int)-1) * 245407146942521838629 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55185092110086051529 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (13971522431 : Int) * 245407146942521838629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190222054832435787099 rfl
  have hBridge5 : (rup q11EdgeS000G035082F02AtanRatio) = N3.frac (13971522431) 1099511627776 := root129_rup_cert (13971522431 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F02AtanUp = N3.frac (13971522431) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13971522431 : Int) * 1099511627776 = (13971522431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082F02AtanRatio) = q11EdgeS000G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082F02AtanH0 : Rat := ((1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G035082F02AtanH1 : Rat := ((1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G035082F02AtanH2 : Rat := ((19129434609407966599331056505748344102623264850909808734657335226667309637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G035082F02AtanH3 : Rat := ((9041905846098003555978432196212172765566215186239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G035082F02AtanH4 : Rat := ((3324106796202453245955959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F02AtanP1 : Rat := ((48800859752998276225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G035082F02AtanP2 : Rat := ((2381523912631806977604958547821400250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G035082F02AtanP3 : Rat := ((116220414458756532229683897036537876335408904761407978890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G035082F02AtanP4 : Rat := ((5671656146437110594268494599761232996357133391091024635171770055476812812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G035082F02AtanP5 : Rat := ((276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G035082F02AtanP6 : Rat := ((13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G035082F02AtanH6_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 6 0 = q11EdgeS000G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082F02AtanH5_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 5 1 = q11EdgeS000G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48800859752998276225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH6)) = q11EdgeS000G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 5 0 q11EdgeS000G035082F02AtanH6 q11EdgeS000G035082F02AtanH5 q11EdgeS000G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a09ddfdabec65dbb : q11EdgeS000G035082F02AtanH4 = N3.frac (3324106796202453245955959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanH4_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 4 2 = q11EdgeS000G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH4 = N3.frac (3324106796202453245955959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a09ddfdabec65dbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48800859752998276225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-48800859752998276225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH5) = N3.frac (-48800859752998276225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-48800859752998276225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324106796202453245955959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH5)) = N3.frac (3324106796202453245955959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324106796202453245955959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324106796202453245955959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH5)) = q11EdgeS000G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 4 1 q11EdgeS000G035082F02AtanH5 q11EdgeS000G035082F02AtanH4 q11EdgeS000G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2edc0fd12c34aae2 : q11EdgeS000G035082F02AtanH3 = N3.frac (9041905846098003555978432196212172765566215186239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanH3_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 3 3 = q11EdgeS000G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH3 = N3.frac (9041905846098003555978432196212172765566215186239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2edc0fd12c34aae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH4 = N3.frac (3324106796202453245955959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a09ddfdabec65dbb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48800859752998276225 : Int) * (3324106796202453245955959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-162219269565464343838243745689774079266774775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH4) = N3.frac (-162219269565464343838243745689774079266774775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-162219269565464343838243745689774079266774775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041905846098003555978432196212172765566215186239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH4)) = N3.frac (9041905846098003555978432196212172765566215186239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041905846098003555978432196212172765566215186239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041905846098003555978432196212172765566215186239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH4)) = q11EdgeS000G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 3 2 q11EdgeS000G035082F02AtanH4 q11EdgeS000G035082F02AtanH3 q11EdgeS000G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e90df929530893df : q11EdgeS000G035082F02AtanH2 = N3.frac (19129434609407966599331056505748344102623264850909808734657335226667309637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanH2_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 2 4 = q11EdgeS000G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH2 = N3.frac (19129434609407966599331056505748344102623264850909808734657335226667309637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e90df929530893df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH3 = N3.frac (9041905846098003555978432196212172765566215186239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2edc0fd12c34aae2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48800859752998276225 : Int) * (9041905846098003555978432196212172765566215186239 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-441252779095243887617348896714090314241843989300559250636384340867775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH3) = N3.frac (-441252779095243887617348896714090314241843989300559250636384340867775) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-441252779095243887617348896714090314241843989300559250636384340867775 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129434609407966599331056505748344102623264850909808734657335226667309637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH3)) = N3.frac (19129434609407966599331056505748344102623264850909808734657335226667309637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129434609407966599331056505748344102623264850909808734657335226667309637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129434609407966599331056505748344102623264850909808734657335226667309637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH3)) = q11EdgeS000G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 2 3 q11EdgeS000G035082F02AtanH3 q11EdgeS000G035082F02AtanH2 q11EdgeS000G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c68640d8b1ec04bd : q11EdgeS000G035082F02AtanH1 = N3.frac (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanH1_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 1 5 = q11EdgeS000G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH1 = N3.frac (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c68640d8b1ec04bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH2 = N3.frac (19129434609407966599331056505748344102623264850909808734657335226667309637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e90df929530893df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48800859752998276225 : Int) * (19129434609407966599331056505748344102623264850909808734657335226667309637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-186706571105573907506743879987343683394434878206473706218739725970749251847406398243866096065 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH2) = N3.frac (-186706571105573907506743879987343683394434878206473706218739725970749251847406398243866096065) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-186706571105573907506743879987343683394434878206473706218739725970749251847406398243866096065 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH2)) = N3.frac (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH2)) = q11EdgeS000G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 1 4 q11EdgeS000G035082F02AtanH2 q11EdgeS000G035082F02AtanH1 q11EdgeS000G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_526a012116b64fc1 : q11EdgeS000G035082F02AtanH0 = N3.frac (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanH0_exact : hsum (-q11EdgeS000G035082F02AtanDown ^ 2) 0 6 = q11EdgeS000G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge8 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (-48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F02AtanH0 = N3.frac (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_526a012116b64fc1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F02AtanH1 = N3.frac (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c68640d8b1ec04bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48800859752998276225 : Int) * (1927207845373153133253626123796444447227639723967054424175682086082360331433027464911538329538111 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-94049399776933233934599070939045027119840108618500835922050452806779706305085834206664794604354924292562583442710975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH1) = N3.frac (-94049399776933233934599070939045027119840108618500835922050452806779706305085834206664794604354924292562583442710975) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-94049399776933233934599070939045027119840108618500835922050452806779706305085834206664794604354924292562583442710975 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH1)) = N3.frac (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F02AtanDown ^ 2)) * q11EdgeS000G035082F02AtanH1)) = q11EdgeS000G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F02AtanDown ^ 2) 0 5 q11EdgeS000G035082F02AtanH1 q11EdgeS000G035082F02AtanH0 q11EdgeS000G035082F02AtanH1_exact hBridge33
theorem q11EdgeS000G035082F02AtanP0_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9eb083354324d18d : q11EdgeS000G035082F02AtanP1 = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP1_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP1 = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9eb083354324d18d
  have hBridge2 : q11EdgeS000G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP0 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48800859752998276225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (48800859752998276225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP0 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 0 q11EdgeS000G035082F02AtanP0 q11EdgeS000G035082F02AtanP1 q11EdgeS000G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6bbadaa8cef1ed56 : q11EdgeS000G035082F02AtanP2 = N3.frac (2381523912631806977604958547821400250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP2_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP2 = N3.frac (2381523912631806977604958547821400250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bbadaa8cef1ed56
  have hBridge2 : q11EdgeS000G035082F02AtanP1 = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9eb083354324d18d
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48800859752998276225 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2381523912631806977604958547821400250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP1 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (2381523912631806977604958547821400250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2381523912631806977604958547821400250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2381523912631806977604958547821400250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP1 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 1 q11EdgeS000G035082F02AtanP1 q11EdgeS000G035082F02AtanP2 q11EdgeS000G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe1ebb79cb0ef282 : q11EdgeS000G035082F02AtanP3 = N3.frac (116220414458756532229683897036537876335408904761407978890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP3_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP3 = N3.frac (116220414458756532229683897036537876335408904761407978890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe1ebb79cb0ef282
  have hBridge2 : q11EdgeS000G035082F02AtanP2 = N3.frac (2381523912631806977604958547821400250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6bbadaa8cef1ed56
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2381523912631806977604958547821400250625 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (116220414458756532229683897036537876335408904761407978890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP2 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (116220414458756532229683897036537876335408904761407978890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116220414458756532229683897036537876335408904761407978890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (116220414458756532229683897036537876335408904761407978890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP2 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 2 q11EdgeS000G035082F02AtanP2 q11EdgeS000G035082F02AtanP3 q11EdgeS000G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_36434bdc93be5f82 : q11EdgeS000G035082F02AtanP4 = N3.frac (5671656146437110594268494599761232996357133391091024635171770055476812812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP4_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP4 = N3.frac (5671656146437110594268494599761232996357133391091024635171770055476812812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36434bdc93be5f82
  have hBridge2 : q11EdgeS000G035082F02AtanP3 = N3.frac (116220414458756532229683897036537876335408904761407978890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fe1ebb79cb0ef282
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116220414458756532229683897036537876335408904761407978890625 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5671656146437110594268494599761232996357133391091024635171770055476812812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP3 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (5671656146437110594268494599761232996357133391091024635171770055476812812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5671656146437110594268494599761232996357133391091024635171770055476812812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5671656146437110594268494599761232996357133391091024635171770055476812812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP3 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 3 q11EdgeS000G035082F02AtanP3 q11EdgeS000G035082F02AtanP4 q11EdgeS000G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dcca891d59b74279 : q11EdgeS000G035082F02AtanP5 = N3.frac (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP5_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP5 = N3.frac (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dcca891d59b74279
  have hBridge2 : q11EdgeS000G035082F02AtanP4 = N3.frac (5671656146437110594268494599761232996357133391091024635171770055476812812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_36434bdc93be5f82
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5671656146437110594268494599761232996357133391091024635171770055476812812890625 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP4 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP4 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 4 q11EdgeS000G035082F02AtanP4 q11EdgeS000G035082F02AtanP5 q11EdgeS000G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_666529147884d792 : q11EdgeS000G035082F02AtanP6 = N3.frac (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanP6_exact : (q11EdgeS000G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G035082F02AtanP6 = N3.frac (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_666529147884d792
  have hBridge2 : q11EdgeS000G035082F02AtanP5 = N3.frac (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_dcca891d59b74279
  have hBridge3 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6985761215 : Int) * (6985761215 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (48800859752998276225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F02AtanDown ^ 2) = (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanDown) := pow_two q11EdgeS000G035082F02AtanDown
  have hBridge10 : (q11EdgeS000G035082F02AtanDown ^ 2) = N3.frac (48800859752998276225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276781696169508088086373465959071163567301723100338097360474313611098478407381441610509084462890625 : Int) * (48800859752998276225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F02AtanP5 * (q11EdgeS000G035082F02AtanDown ^ 2)) = N3.frac (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F02AtanP5 * (q11EdgeS000G035082F02AtanDown ^ 2)) = q11EdgeS000G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F02AtanDown ^ 2) 5 q11EdgeS000G035082F02AtanP5 q11EdgeS000G035082F02AtanP6 q11EdgeS000G035082F02AtanP5_exact hBridge19
def q11EdgeS000G035082F02AtanSeries : QI := ⟨((47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Rat) / (9009 * 2 ^ 507)), ((47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G035082F02AtanShifted : QI := ⟨((47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Rat) / (9009 * 2 ^ 507)), ((47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G035082F02AtanPositive : QI := ⟨((560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G035082F02AtanValue : QI := ⟨((1713138055661 : Rat) / 1099511627776), ((1713138055663 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c7f4427222a98309 : q11EdgeS000G035082F02AtanSeries.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2539b23268bffc9a : q11EdgeS000G035082F02AtanSeries.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanSeries_exact : atser q11EdgeS000G035082F02AtanRatio = q11EdgeS000G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082F02AtanRatio q11EdgeS000G035082F02AtanDown q11EdgeS000G035082F02AtanUp q11EdgeS000G035082F02AtanH0 q11EdgeS000G035082F02AtanP6 q11EdgeS000G035082F02AtanSeries
    q11EdgeS000G035082F02AtanDown_exact q11EdgeS000G035082F02AtanUp_exact q11EdgeS000G035082F02AtanH0_exact q11EdgeS000G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02AtanDown = N3.frac (6985761215) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082F02AtanUp = N3.frac (13971522431) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F02AtanH0 = N3.frac (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_526a012116b64fc1
  have hBridge7 : q11EdgeS000G035082F02AtanP6 = N3.frac (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_666529147884d792
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6985761215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6985761215 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6985761215 : Int) * (1747463729422711008789065387450630514455776756015064989780920658612299472303139199203238872142051423576763002042645192257 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (12207364345620428905352177099751562375180662094868558961315926883926057375580236540540145015390286805358087554916476560075168912255 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) = N3.frac (12207364345620428905352177099751562375180662094868558961315926883926057375580236540540145015390286805358087554916476560075168912255) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6985761215 : Int) * (13507184736965144412333967068844610402973130967759861610643629178790378277420375560729795597861444568306445605712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) = N3.frac (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat)) = N3.frac (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((12207364345620428905352177099751562375180662094868558961315926883926057375580236540540145015390286805358087554916476560075168912255 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) - ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat))) = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((12207364345620428905352177099751562375180662094868558961315926883926057375580236540540145015390286805358087554916476560075168912255 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (94357967259331082642556594776621914214875219001692256673401695904036125185581769842880083182418216409147585946896293753662109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47962843327306629639516484481463818575422081239972187509869842765210523586459274003622263580047838253488451586964171082534570454356205630274409017581204235 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) + ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat))) = N3.frac (47962843327306629639516484481463818575422081239972187509869842765210523586459274003622263580047838253488451586964171082534570454356205630274409017581204235) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13971522431 : Int) * 549755813888 - (6985761215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G035082F02AtanUp - q11EdgeS000G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((47962843327306629639516484481463818575422081239972187509869842765210523586459274003622263580047838253488451586964171082534570454356205630274409017581204235 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) + ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F02AtanUp - q11EdgeS000G035082F02AtanDown)) = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082F02AtanSeries.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7f4427222a98309
  have hBridge52 : q11EdgeS000G035082F02AtanSeries.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2539b23268bffc9a
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) - ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat))) = q11EdgeS000G035082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanH0) + ((q11EdgeS000G035082F02AtanDown * q11EdgeS000G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F02AtanUp - q11EdgeS000G035082F02AtanDown)) = q11EdgeS000G035082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e4c968dc6b077aad : q11EdgeS000G035082F02AtanShifted.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c891f261f5c1882 : q11EdgeS000G035082F02AtanShifted.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanShifted_exact : atanS q11EdgeS000G035082F02AtanReduced = q11EdgeS000G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082F02AtanReduced q11EdgeS000G035082F02AtanRatio q11EdgeS000G035082F02AtanIndex q11EdgeS000G035082F02AtanSeries q11EdgeS000G035082F02AtanShifted
    q11EdgeS000G035082F02AtanIndex_exact q11EdgeS000G035082F02AtanRatio_exact q11EdgeS000G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02AtanSeries.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c7f4427222a98309
  have hBridge5 : q11EdgeS000G035082F02AtanSeries.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2539b23268bffc9a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082F02AtanSeries.lo) = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082F02AtanSeries.hi) = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082F02AtanShifted.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c968dc6b077aad
  have hBridge17 : q11EdgeS000G035082F02AtanShifted.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c891f261f5c1882
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082F02AtanSeries.lo) = q11EdgeS000G035082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082F02AtanSeries.hi) = q11EdgeS000G035082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_843d760594ae98a0 : q11EdgeS000G035082F02AtanPositive.lo = N3.frac (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_728a087786e65f26 : q11EdgeS000G035082F02AtanPositive.hi = N3.frac (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F02AtanPositive_exact : atanP q11EdgeS000G035082F02AtanMagnitude = q11EdgeS000G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082F02AtanMagnitude q11EdgeS000G035082F02AtanReduced q11EdgeS000G035082F02AtanShifted q11EdgeS000G035082F02AtanPositive
    q11EdgeS000G035082F02AtanReduced_exact q11EdgeS000G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02AtanMagnitude = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (245407146942521838629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 242288752037521838628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082F02AtanShifted.lo = N3.frac (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e4c968dc6b077aad
  have hBridge24 : q11EdgeS000G035082F02AtanShifted.hi = N3.frac (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c891f261f5c1882
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (47962843330739714684657692246663624415657266206828769622573544559410980745793377274499615688405240314340380196361007120434076346161026286145345072552440587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F02AtanShifted.hi) = N3.frac (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (47962843327306629639516353701321197142541538656531827111896740948156987240991524668871740585978331037155449355168880250886627375802083232011266441897610485 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F02AtanShifted.lo) = N3.frac (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082F02AtanPositive.lo = N3.frac (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_843d760594ae98a0
  have hBridge46 : q11EdgeS000G035082F02AtanPositive.hi = N3.frac (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_728a087786e65f26
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F02AtanShifted.hi) = q11EdgeS000G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F02AtanShifted.lo) = q11EdgeS000G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082F02AtanValue_exact : atanI q11EdgeS000G035082F02AtanArgument = q11EdgeS000G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082F02AtanArgument q11EdgeS000G035082F02AtanMagnitude q11EdgeS000G035082F02AtanPositive q11EdgeS000G035082F02AtanValue
    q11EdgeS000G035082F02AtanMagnitude_exact q11EdgeS000G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02AtanArgument = N3.frac (245407146942521838629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (245407146942521838629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245407146942521838629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F02AtanPositive.lo = N3.frac (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_843d760594ae98a0
  have hBridge10 : q11EdgeS000G035082F02AtanPositive.hi = N3.frac (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_728a087786e65f26
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713138055661 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 323214463445697054287981809698941337603478093349035657115840625055665936853867106681071971039829119647346070594289433940770146440976867777356385928571985742201263275114496 rfl
  have hInt13 : (560889114299311399401514270447433317237689736762976115150136826617124463150548004702883101169849960486054314351948679451807461053040541662032434516331957351086820550101221 : Int) * 1099511627776 < ((1713138055661 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36770594983701653072233351174103593577182651192004024139713231574925730282481929756225151296158069705343603933361795059743015964075396700395526974903214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G035082F02AtanPositive.lo) = N3.frac (1713138055661) 1099511627776 := root129_rdn_cert (1713138055661 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713138055663 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 323214465424749555423597964372058337166410715635710942015426747617696091219085419839358198881497008155053369248191589112994124830899990397818697740011327210190240871350271 rfl
  have hInt17 : (560889114299638803906673164335594565084442187341348845462347045967428804919329002422089132921519379358768232485562373835684428042389359850619259230969411790808038610712347 : Int) * 1099511627776 ≤ (1713138055663 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36770593004649151936617196500986594014250028905328739240127109012895575917263616597938923454490181197636305279459639887519037574152274079933215163463872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G035082F02AtanPositive.hi) = N3.frac (1713138055663) 1099511627776 := root129_rup_cert (1713138055663 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082F02AtanValue.lo = N3.frac (1713138055661) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G035082F02AtanValue.hi = N3.frac (1713138055663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713138055661 : Int) * 1099511627776 = (1713138055661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082F02AtanPositive.lo) = q11EdgeS000G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713138055663 : Int) * 1099511627776 = (1713138055663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082F02AtanPositive.hi) = q11EdgeS000G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082F02 : EV := ⟨⟨((3289643024223 : Rat) / 1099511627776), ((822410756083 : Rat) / 274877906944)⟩, ⟨((3496963556605 : Rat) / 2199023255552), ((3496963556649 : Rat) / 2199023255552)⟩, ⟨((1713138055661 : Rat) / 1099511627776), ((1713138055663 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G035082F02AtU_exact : edge q11EdgeS000G035082F02U q11EdgeS000G035082Y = q11EdgeS000G035082F02 := by
  refine q11Edge082_exact q11EdgeS000G035082F02U q11EdgeS000G035082Y q11EdgeS000G035082F02LogArgument q11EdgeS000G035082F02AtanArgument q11EdgeS000G035082F02LogValue q11EdgeS000G035082F02AtanValue q11EdgeS000G035082F02
    q11EdgeS000G035082F02LogArgument_exact q11EdgeS000G035082F02AtanArgument_exact q11EdgeS000G035082F02LogValue_exact q11EdgeS000G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F02U = N3.frac (245407146942521838629) (50037086961665605000) := rfl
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
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (245407146942521838629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245407146942521838629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082F02LogValue.lo = N3.frac (3496963556605) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082F02LogValue.hi = N3.frac (3496963556649) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496963556605 : Int) * (2199023255552 : Int) = (3496963556605 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) = N3.frac (3496963556605) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496963556649 : Int) * (2199023255552 : Int) = (3496963556649 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) = N3.frac (3496963556649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082F02AtanValue.lo = N3.frac (1713138055661) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G035082F02AtanValue.hi = N3.frac (1713138055663) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496963556605 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297940301053 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297940301053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (245407146942521838629 : Int) * (1297940301053 : Int) * (110032717868780430931483688960000 : Int) = (318523826183134603717151344776337 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (318523826183134603717151344776337) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (1713138055661 : Int) * (171926121669969423330443264 : Int) = (16694503076046465022515625 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.lo) = N3.frac (16694503076046465022515625) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((318523826183134603717151344776337 : Int) * 171926121669969423330443264 + (16694503076046465022515625 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (329208308151804341331561344776337 : Int) * 110032717868780430931483688960000 * 171926121669969423330443264 := rfl
  have hBridge57 : ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.lo)) = N3.frac (329208308151804341331561344776337) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496963556649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297940301097 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297940301097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (245407146942521838629 : Int) * (1297940301097 : Int) * (110032717868780430931483688960000 : Int) = (318523826193932518182622305676013 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (318523826193932518182622305676013) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (1713138055663 : Int) * (171926121669969423330443264 : Int) = (16694503076065954990671875 : Int) * 10007417392333121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.hi) = N3.frac (16694503076065954990671875) (171926121669969423330443264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (171926121669969423330443264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((318523826193932518182622305676013 : Int) * 171926121669969423330443264 + (16694503076065954990671875 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (329208308162614729376652305676013 : Int) * 110032717868780430931483688960000 * 171926121669969423330443264 := rfl
  have hBridge77 : ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.hi)) = N3.frac (329208308162614729376652305676013) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3289643024223 : Int) * 110032717868780430931483688960000 ≤ (329208308151804341331561344776337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42413362721354063859171838656512 rfl
  have hInt80 : (329208308151804341331561344776337 : Int) * 1099511627776 < ((3289643024223 : Int)+1) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67619355147426367072311850303487 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.lo))) = N3.frac (3289643024223) 1099511627776 := root129_rdn_cert (3289643024223 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3289643024332 : Int)-1) * 110032717868780430931483688960000 < (329208308162614729376652305676013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45027189241240428045661621977087 rfl
  have hInt84 : (329208308162614729376652305676013 : Int) * 1099511627776 ≤ (3289643024332 : Int) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65005528627540002885822066982912 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.hi))) = N3.frac (3289643024332) 1099511627776 := root129_rup_cert (3289643024332 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082F02.g.lo = N3.frac (3289643024223) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3289643024223 : Int) * 1099511627776 = (3289643024223 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.lo))) = q11EdgeS000G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082F02.g.hi = N3.frac (822410756083) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3289643024332 : Int) * 274877906944 = (822410756083 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F02AtanValue.hi))) = q11EdgeS000G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082F02.l.lo = N3.frac (3496963556605) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496963556605 : Int) * 2199023255552 = (3496963556605 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.lo) = q11EdgeS000G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082F02.l.hi = N3.frac (3496963556649) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496963556649 : Int) * 2199023255552 = (3496963556649 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F02LogValue.hi) = q11EdgeS000G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082F02.a.lo = N3.frac (1713138055661) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713138055661 : Int) * 1099511627776 = (1713138055661 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G035082F02AtanValue.lo = q11EdgeS000G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082F02.a.hi = N3.frac (1713138055663) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713138055663 : Int) * 1099511627776 = (1713138055663 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G035082F02AtanValue.hi = q11EdgeS000G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082F02_exact : edge (q11EdgeS000G035082X + frequencyEdge 2) q11EdgeS000G035082Y = q11EdgeS000G035082F02 := by
  rw [q11EdgeS000G035082F02U_exact]
  exact q11EdgeS000G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
