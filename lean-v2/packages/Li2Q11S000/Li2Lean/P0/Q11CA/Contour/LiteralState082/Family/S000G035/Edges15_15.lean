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
def q11EdgeS000G035082E2U : Rat := ((20240255615026616129 : Rat) / 50037086961665605000)
def q11EdgeS000G035082E2LogArgument : Rat := ((419392334145146421758884337088322944641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082E2AtanArgument : Rat := ((20240255615026616129 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082E2U_exact : q11EdgeS000G035082X - 2 = q11EdgeS000G035082E2U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 1 - (2 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (20240255615026616129 : Int) * 50037086961665605000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082X - (2 : Rat)) = N3.frac (20240255615026616129) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082E2U = N3.frac (20240255615026616129) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20240255615026616129 : Int) * 50037086961665605000 = (20240255615026616129 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X - (2 : Rat)) = q11EdgeS000G035082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082E2LogArgument_exact : q11EdgeS000G035082E2U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082E2LogArgument := by
  have hBridge1 : q11EdgeS000G035082E2U = N3.frac (20240255615026616129) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20240255615026616129 : Int) * (20240255615026616129 : Int) * (2503710071609286086054795840016025000000 : Int) = (409667947361616462733884337088322944641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082E2U * q11EdgeS000G035082E2U) = N3.frac (409667947361616462733884337088322944641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2U ^ 2) = (q11EdgeS000G035082E2U * q11EdgeS000G035082E2U) := pow_two q11EdgeS000G035082E2U
  have hBridge8 : (q11EdgeS000G035082E2U ^ 2) = N3.frac (409667947361616462733884337088322944641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((409667947361616462733884337088322944641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082E2U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082E2LogArgument = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 = (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082E2U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082E2AtanArgument_exact : q11EdgeS000G035082E2U / q11EdgeS000G035082Y = q11EdgeS000G035082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G035082E2U = N3.frac (20240255615026616129) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (20240255615026616129 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (20240255615026616129 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082E2U / q11EdgeS000G035082Y) = N3.frac (20240255615026616129) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082E2AtanArgument = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20240255615026616129 : Int) * 3118394905000000000 = (20240255615026616129 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082E2U / q11EdgeS000G035082Y) = q11EdgeS000G035082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082E2LogK : Int := -2
def q11EdgeS000G035082E2LogDown : Rat := ((368354749395 : Rat) / 549755813888)
def q11EdgeS000G035082E2LogUp : Rat := ((736709498791 : Rat) / 1099511627776)
def q11EdgeS000G035082E2LogY : Rat := ((-181401064493 : Rat) / 918110563283)
theorem q11EdgeS000G035082E2LogK_exact : logRed q11EdgeS000G035082E2LogArgument = q11EdgeS000G035082E2LogK := by
  have hBridge1 : q11EdgeS000G035082E2LogArgument = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1168285174602616727948735311924617200961 : Int) * 419392334145146421758884337088322944641 + (-195697517807574290039979121912151527151 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082E2LogArgument.num = (419392334145146421758884337088322944641 : Int) ∧ q11EdgeS000G035082E2LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (1168285174602616727948735311924617200961) (-195697517807574290039979121912151527151) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 419392334145146421758884337088322944641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (419392334145146421758884337088322944641 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 419392334145146421758884337088322944641 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (419392334145146421758884337088322944641 : Int) * 4 * (625927517902321521513698960004006250000 : Int) = (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G035082E2LogArgument / pow2z (-2 : Int)) = N3.frac (419392334145146421758884337088322944641) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (419392334145146421758884337088322944641 : Int) * 3 ≤ (4 : Int) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245533069173846820778142828751056166077 rfl
  have hBridge43 : (q11EdgeS000G035082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (625927517902321521513698960004006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625927517902321521513698960004006249999 rfl
  have hInt46 : (2 : Int) * 625927517902321521513698960004006250000 ≤ (419392334145146421758884337088322944641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6321966630796222249255091256956333923 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (128 : Int) - 130 = -2 := rfl
  have he : (Nat.log2 q11EdgeS000G035082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 419392334145146421758884337088322944641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G035082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS000G035082E2LogDown_exact : rdn (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK) = q11EdgeS000G035082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G035082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G035082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G035082E2LogArgument = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := rfl
  have hInt11 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (419392334145146421758884337088322944641 : Int) * 4 * (625927517902321521513698960004006250000 : Int) = (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK) = N3.frac (419392334145146421758884337088322944641) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (625927517902321521513698960004006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (736709498790 : Int) * 625927517902321521513698960004006250000 ≤ (419392334145146421758884337088322944641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18007346185379518196948314668008448416 rfl
  have hInt19 : (419392334145146421758884337088322944641 : Int) * 1099511627776 < ((736709498790 : Int)+1) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607920171716942003316750645335997801583 rfl
  have hBridge20 : (rdn (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK)) = N3.frac (736709498790) 1099511627776 := root129_rdn_cert (736709498790 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G035082E2LogDown = N3.frac (368354749395) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (736709498790 : Int) * 549755813888 = (368354749395 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK)) = q11EdgeS000G035082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G035082E2LogUp_exact : rup (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK) = q11EdgeS000G035082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS000G035082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS000G035082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G035082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G035082E2LogArgument = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := rfl
  have hInt18 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625927517902321521513698960004006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (419392334145146421758884337088322944641 : Int) * 4 * (625927517902321521513698960004006250000 : Int) = (419392334145146421758884337088322944641 : Int) * 2503710071609286086054795840016025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK) = N3.frac (419392334145146421758884337088322944641) (625927517902321521513698960004006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (625927517902321521513698960004006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((736709498791 : Int)-1) * 625927517902321521513698960004006250000 < (419392334145146421758884337088322944641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18007346185379518196948314668008448415 rfl
  have hInt26 : (419392334145146421758884337088322944641 : Int) * 1099511627776 ≤ (736709498791 : Int) * 625927517902321521513698960004006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 607920171716942003316750645335997801584 rfl
  have hBridge27 : (rup (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK)) = N3.frac (736709498791) 1099511627776 := root129_rup_cert (736709498791 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G035082E2LogUp = N3.frac (736709498791) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (736709498791 : Int) * 1099511627776 = (736709498791 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G035082E2LogArgument / pow2z q11EdgeS000G035082E2LogK)) = q11EdgeS000G035082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G035082E2LogY_exact : logCoordinate q11EdgeS000G035082E2LogDown = q11EdgeS000G035082E2LogY := by
  have hBridge1 : q11EdgeS000G035082E2LogDown = N3.frac (368354749395) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((368354749395 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-181401064493 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082E2LogDown - (1 : Rat)) = N3.frac (-181401064493) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((368354749395 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (918110563283 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082E2LogDown + (1 : Rat)) = N3.frac (918110563283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-181401064493 : Int) * 549755813888 * (918110563283 : Int) = (-181401064493 : Int) * 549755813888 * (918110563283 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082E2LogDown - (1 : Rat)) / (q11EdgeS000G035082E2LogDown + (1 : Rat))) = N3.frac (-181401064493) (918110563283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082E2LogDown = ((q11EdgeS000G035082E2LogDown - (1 : Rat)) / (q11EdgeS000G035082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082E2LogDown = N3.frac (-181401064493) (918110563283) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt23 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-181401064493 : Int) * 918110563283 = (-181401064493 : Int) * 918110563283 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082E2LogDown = q11EdgeS000G035082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082E2LogH0 : Rat := ((135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732 : Rat) / 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435)
def q11EdgeS000G035082E2LogH1 : Rat := ((54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353 : Rat) / 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915)
def q11EdgeS000G035082E2LogH2 : Rat := ((38817157620104471415581881721306117268533649284374893728808795005238923552 : Rat) / 188660273134082787340620548108466995452753572692513981981487160346741675235)
def q11EdgeS000G035082E2LogH3 : Rat := ((6595098627598509781266812069179529310518566922749 : Rat) / 44763134102719525065886790081159266375868906431023)
def q11EdgeS000G035082E2LogH4 : Rat := ((869850380574804084840220 : Rat) / 7586343057706447929642801)
def q11EdgeS000G035082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082E2LogP1 : Rat := ((32906346199193545347049 : Rat) / 842927006411827547738089)
def q11EdgeS000G035082E2LogP2 : Rat := ((1082827620181179487991437453834866317853008401 : Rat) / 710525938138405159775980794939035974220141371921)
def q11EdgeS000G035082E2LogP3 : Rat := ((35631900543730747583546013143806654122098314954386799054540257558649 : Rat) / 598921502012961229652763644788784112548424040293695180893610032846798969)
def q11EdgeS000G035082E2LogP4 : Rat := ((1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801 : Rat) / 504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241)
def q11EdgeS000G035082E2LogP5 : Rat := ((38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249 : Rat) / 425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449)
def q11EdgeS000G035082E2LogP6 : Rat := ((1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201 : Rat) / 358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961)
theorem q11EdgeS000G035082E2LogH6_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 6 0 = q11EdgeS000G035082E2LogH6 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082E2LogH5_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 5 1 = q11EdgeS000G035082E2LogH5 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 842927006411827547738089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH6)) = q11EdgeS000G035082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 5 0 q11EdgeS000G035082E2LogH6 q11EdgeS000G035082E2LogH5 q11EdgeS000G035082E2LogH6_exact hBridge32
theorem q11EdgeS000G035082E2LogH4_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 4 2 = q11EdgeS000G035082E2LogH4 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH4 = N3.frac (869850380574804084840220) (7586343057706447929642801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (1 : Int) * (842927006411827547738089 : Int) = (2991486018108504122459 : Int) * 842927006411827547738089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH5) = N3.frac (2991486018108504122459) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7586343057706447929642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 842927006411827547738089 + (2991486018108504122459 : Int) * 9) * (7586343057706447929642801 : Int) = (869850380574804084840220 : Int) * 9 * 842927006411827547738089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH5)) = N3.frac (869850380574804084840220) (7586343057706447929642801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7586343057706447929642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7586343057706447929642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (869850380574804084840220 : Int) * 7586343057706447929642801 = (869850380574804084840220 : Int) * 7586343057706447929642801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH5)) = q11EdgeS000G035082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 4 1 q11EdgeS000G035082E2LogH5 q11EdgeS000G035082E2LogH4 q11EdgeS000G035082E2LogH5_exact hBridge32
theorem q11EdgeS000G035082E2LogH3_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 3 3 = q11EdgeS000G035082E2LogH3 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH3 = N3.frac (6595098627598509781266812069179529310518566922749) (44763134102719525065886790081159266375868906431023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH4 = N3.frac (869850380574804084840220) (7586343057706447929642801) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7586343057706447929642801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6394733443245646437983827154451323767981272347289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (869850380574804084840220 : Int) * (6394733443245646437983827154451323767981272347289 : Int) = (28623597764694763326140702104029363219613510780 : Int) * 842927006411827547738089 * 7586343057706447929642801 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH4) = N3.frac (28623597764694763326140702104029363219613510780) (6394733443245646437983827154451323767981272347289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6394733443245646437983827154451323767981272347289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44763134102719525065886790081159266375868906431023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6394733443245646437983827154451323767981272347289 + (28623597764694763326140702104029363219613510780 : Int) * 7) * (44763134102719525065886790081159266375868906431023 : Int) = (6595098627598509781266812069179529310518566922749 : Int) * 7 * 6394733443245646437983827154451323767981272347289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH4)) = N3.frac (6595098627598509781266812069179529310518566922749) (44763134102719525065886790081159266375868906431023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44763134102719525065886790081159266375868906431023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44763134102719525065886790081159266375868906431023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6595098627598509781266812069179529310518566922749 : Int) * 44763134102719525065886790081159266375868906431023 = (6595098627598509781266812069179529310518566922749 : Int) * 44763134102719525065886790081159266375868906431023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH4)) = q11EdgeS000G035082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 3 2 q11EdgeS000G035082E2LogH4 q11EdgeS000G035082E2LogH3 q11EdgeS000G035082E2LogH4_exact hBridge32
theorem q11EdgeS000G035082E2LogH2_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 2 4 = q11EdgeS000G035082E2LogH2 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH2 = N3.frac (38817157620104471415581881721306117268533649284374893728808795005238923552) (188660273134082787340620548108466995452753572692513981981487160346741675235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH3 = N3.frac (6595098627598509781266812069179529310518566922749) (44763134102719525065886790081159266375868906431023) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44763134102719525065886790081159266375868906431023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37732054626816557468124109621693399090550714538502796396297432069348335047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (6595098627598509781266812069179529310518566922749 : Int) * (37732054626816557468124109621693399090550714538502796396297432069348335047 : Int) = (217020598657582789491554419922543635596586949174419466502272587178117701 : Int) * 842927006411827547738089 * 44763134102719525065886790081159266375868906431023 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH3) = N3.frac (217020598657582789491554419922543635596586949174419466502272587178117701) (37732054626816557468124109621693399090550714538502796396297432069348335047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37732054626816557468124109621693399090550714538502796396297432069348335047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (188660273134082787340620548108466995452753572692513981981487160346741675235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37732054626816557468124109621693399090550714538502796396297432069348335047 + (217020598657582789491554419922543635596586949174419466502272587178117701 : Int) * 5) * (188660273134082787340620548108466995452753572692513981981487160346741675235 : Int) = (38817157620104471415581881721306117268533649284374893728808795005238923552 : Int) * 5 * 37732054626816557468124109621693399090550714538502796396297432069348335047 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH3)) = N3.frac (38817157620104471415581881721306117268533649284374893728808795005238923552) (188660273134082787340620548108466995452753572692513981981487160346741675235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (188660273134082787340620548108466995452753572692513981981487160346741675235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188660273134082787340620548108466995452753572692513981981487160346741675235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38817157620104471415581881721306117268533649284374893728808795005238923552 : Int) * 188660273134082787340620548108466995452753572692513981981487160346741675235 = (38817157620104471415581881721306117268533649284374893728808795005238923552 : Int) * 188660273134082787340620548108466995452753572692513981981487160346741675235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH3)) = q11EdgeS000G035082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 2 3 q11EdgeS000G035082E2LogH3 q11EdgeS000G035082E2LogH2 q11EdgeS000G035082E2LogH3_exact hBridge32
theorem q11EdgeS000G035082E2LogH1_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 1 5 = q11EdgeS000G035082E2LogH1 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH1 = N3.frac (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353) (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH2 = N3.frac (38817157620104471415581881721306117268533649284374893728808795005238923552) (188660273134082787340620548108466995452753572692513981981487160346741675235) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188660273134082787340620548108466995452753572692513981981487160346741675235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (38817157620104471415581881721306117268533649284374893728808795005238923552 : Int) * (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) = (1277330827115821539192075857772934624898887174396793891422095017618178829030859244080035019798048 : Int) * 842927006411827547738089 * 188660273134082787340620548108466995452753572692513981981487160346741675235 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH2) = N3.frac (1277330827115821539192075857772934624898887174396793891422095017618178829030859244080035019798048) (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 + (1277330827115821539192075857772934624898887174396793891422095017618178829030859244080035019798048 : Int) * 3) * (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) = (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353 : Int) * 3 * 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH2)) = N3.frac (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353) (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353 : Int) * 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 = (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353 : Int) * 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH2)) = q11EdgeS000G035082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 1 4 q11EdgeS000G035082E2LogH2 q11EdgeS000G035082E2LogH1 q11EdgeS000G035082E2LogH2_exact hBridge32
theorem q11EdgeS000G035082E2LogH0_exact : hsum (q11EdgeS000G035082E2LogY ^ 2) 0 6 = q11EdgeS000G035082E2LogH0 := by
  have hBridge1 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt2 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge6 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge8 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082E2LogH0 = N3.frac (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732) (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082E2LogH1 = N3.frac (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353) (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915) := rfl
  have hInt19 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32906346199193545347049 : Int) * (54286277247699200915715865705046765270752859136430835187743618243019475917561214796702339978973353 : Int) * (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) = (1786363032978193637918108271185252285310642305367575938477672179993287749306892689963419085933025322785816031969108185297 : Int) * 842927006411827547738089 * 159026839261750138129571369541821491937561915886102123888964569676203891265591066657866914877525915 := rfl
  have hBridge23 : ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH1) = N3.frac (1786363032978193637918108271185252285310642305367575938477672179993287749306892689963419085933025322785816031969108185297) (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 + (1786363032978193637918108271185252285310642305367575938477672179993287749306892689963419085933025322785816031969108185297 : Int) * 1) * (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) = (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732 : Int) * 1 * 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH1)) = N3.frac (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732) (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732 : Int) * 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 = (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732 : Int) * 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082E2LogY ^ 2) * q11EdgeS000G035082E2LogH1)) = q11EdgeS000G035082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 0 5 q11EdgeS000G035082E2LogH1 q11EdgeS000G035082E2LogH0 q11EdgeS000G035082E2LogH1_exact hBridge32
theorem q11EdgeS000G035082E2LogP0_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082E2LogP0 := by
  have hBridge1 : q11EdgeS000G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082E2LogP1_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082E2LogP1 := by
  have hBridge1 : q11EdgeS000G035082E2LogP1 = N3.frac (32906346199193545347049) (842927006411827547738089) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32906346199193545347049 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 1 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP0 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32906346199193545347049 : Int) * 842927006411827547738089 = (32906346199193545347049 : Int) * 842927006411827547738089 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP0 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 0 q11EdgeS000G035082E2LogP0 q11EdgeS000G035082E2LogP1 q11EdgeS000G035082E2LogP0_exact hBridge19
theorem q11EdgeS000G035082E2LogP2_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082E2LogP2 := by
  have hBridge1 : q11EdgeS000G035082E2LogP2 = N3.frac (1082827620181179487991437453834866317853008401) (710525938138405159775980794939035974220141371921) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP1 = N3.frac (32906346199193545347049) (842927006411827547738089) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710525938138405159775980794939035974220141371921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32906346199193545347049 : Int) * (32906346199193545347049 : Int) * (710525938138405159775980794939035974220141371921 : Int) = (1082827620181179487991437453834866317853008401 : Int) * 842927006411827547738089 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP1 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (1082827620181179487991437453834866317853008401) (710525938138405159775980794939035974220141371921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710525938138405159775980794939035974220141371921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710525938138405159775980794939035974220141371921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1082827620181179487991437453834866317853008401 : Int) * 710525938138405159775980794939035974220141371921 = (1082827620181179487991437453834866317853008401 : Int) * 710525938138405159775980794939035974220141371921 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP1 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 1 q11EdgeS000G035082E2LogP1 q11EdgeS000G035082E2LogP2 q11EdgeS000G035082E2LogP1_exact hBridge19
theorem q11EdgeS000G035082E2LogP3_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082E2LogP3 := by
  have hBridge1 : q11EdgeS000G035082E2LogP3 = N3.frac (35631900543730747583546013143806654122098314954386799054540257558649) (598921502012961229652763644788784112548424040293695180893610032846798969) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP2 = N3.frac (1082827620181179487991437453834866317853008401) (710525938138405159775980794939035974220141371921) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (710525938138405159775980794939035974220141371921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598921502012961229652763644788784112548424040293695180893610032846798969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1082827620181179487991437453834866317853008401 : Int) * (32906346199193545347049 : Int) * (598921502012961229652763644788784112548424040293695180893610032846798969 : Int) = (35631900543730747583546013143806654122098314954386799054540257558649 : Int) * 710525938138405159775980794939035974220141371921 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP2 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (35631900543730747583546013143806654122098314954386799054540257558649) (598921502012961229652763644788784112548424040293695180893610032846798969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598921502012961229652763644788784112548424040293695180893610032846798969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598921502012961229652763644788784112548424040293695180893610032846798969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35631900543730747583546013143806654122098314954386799054540257558649 : Int) * 598921502012961229652763644788784112548424040293695180893610032846798969 = (35631900543730747583546013143806654122098314954386799054540257558649 : Int) * 598921502012961229652763644788784112548424040293695180893610032846798969 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP2 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 2 q11EdgeS000G035082E2LogP2 q11EdgeS000G035082E2LogP3 q11EdgeS000G035082E2LogP2_exact hBridge19
theorem q11EdgeS000G035082E2LogP4_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082E2LogP4 := by
  have hBridge1 : q11EdgeS000G035082E2LogP4 = N3.frac (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801) (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP3 = N3.frac (35631900543730747583546013143806654122098314954386799054540257558649) (598921502012961229652763644788784112548424040293695180893610032846798969) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (598921502012961229652763644788784112548424040293695180893610032846798969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35631900543730747583546013143806654122098314954386799054540257558649 : Int) * (32906346199193545347049 : Int) * (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 : Int) = (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801 : Int) * 598921502012961229652763644788784112548424040293695180893610032846798969 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP3 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801) (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801 : Int) * 504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 = (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801 : Int) * 504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP3 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 3 q11EdgeS000G035082E2LogP3 q11EdgeS000G035082E2LogP4 q11EdgeS000G035082E2LogP3_exact hBridge19
theorem q11EdgeS000G035082E2LogP5_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082E2LogP5 := by
  have hBridge1 : q11EdgeS000G035082E2LogP5 = N3.frac (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249) (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP4 = N3.frac (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801) (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1172515655027236707581999603898575764497595942620607928232092497635525759953481566176576801 : Int) * (32906346199193545347049 : Int) * (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 : Int) = (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249 : Int) * 504847108767460755966893236640703149008133066305086107584014506908583781795527195739260047230241 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP4 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249) (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249 : Int) * 425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 = (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249 : Int) * 425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP4 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 4 q11EdgeS000G035082E2LogP4 q11EdgeS000G035082E2LogP5 q11EdgeS000G035082E2LogP4_exact hBridge19
theorem q11EdgeS000G035082E2LogP6_exact : (q11EdgeS000G035082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082E2LogP6 := by
  have hBridge1 : q11EdgeS000G035082E2LogP6 = N3.frac (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201) (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961) := rfl
  have hBridge2 : q11EdgeS000G035082E2LogP5 = N3.frac (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249) (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449) := rfl
  have hBridge3 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hInt4 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge8 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge10 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge9.trans hBridge8
  have hInt11 : (425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38583206068300440823386839236683834432550915770827971498090061601394240805886171597092941034239399015964347210249 : Int) * (32906346199193545347049 : Int) * (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 : Int) = (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201 : Int) * 425549262089021992036037605294874999895677035580240585532263133855176333742215338786555343781972828010375004248948349449 * 842927006411827547738089 := rfl
  have hBridge15 : (q11EdgeS000G035082E2LogP5 * (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201) (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201 : Int) * 358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 = (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201 : Int) * 358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 := rfl
  have hBridge19 : (q11EdgeS000G035082E2LogP5 * (q11EdgeS000G035082E2LogY ^ 2)) = q11EdgeS000G035082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2LogY ^ 2) 5 q11EdgeS000G035082E2LogP5 q11EdgeS000G035082E2LogP6 q11EdgeS000G035082E2LogP5_exact hBridge19
def q11EdgeS000G035082E2LogPositive : QI := ⟨((-1964521725223 : Rat) / 1099511627776), ((-491130430505 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082E2LogPositive_exact : logPos q11EdgeS000G035082E2LogArgument q11EdgeS000G035082E2LogK = q11EdgeS000G035082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082E2LogArgument q11EdgeS000G035082E2LogK q11EdgeS000G035082E2LogDown q11EdgeS000G035082E2LogUp q11EdgeS000G035082E2LogY q11EdgeS000G035082E2LogH0 q11EdgeS000G035082E2LogP6 q11EdgeS000G035082E2LogPositive
    q11EdgeS000G035082E2LogDown_exact q11EdgeS000G035082E2LogUp_exact q11EdgeS000G035082E2LogY_exact q11EdgeS000G035082E2LogH0_exact q11EdgeS000G035082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2LogDown = N3.frac (368354749395) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082E2LogUp = N3.frac (736709498791) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082E2LogY = N3.frac (-181401064493) (918110563283) := rfl
  have hBridge7 : q11EdgeS000G035082E2LogH0 = N3.frac (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732) (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435) := rfl
  have hBridge8 : q11EdgeS000G035082E2LogP6 = N3.frac (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201) (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (368354749395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368354749394 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (918110563283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918110563282 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-181401064493 : Int) * 1 < (0 : Int) * 918110563283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181401064492 rfl
  have hBridge16 : q11EdgeS000G035082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G035082E2LogY) = N3.frac (181401064493) (918110563283) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-181401064493) (918110563283))
  have hInt18 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-181401064493 : Int) * (135834380591020121129269953939070877252448908513143360381140559344373832878104724407728352377254466146053942370387838261732 : Int) * (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) = (-24640501233958348449631370904508535596969571095380175454654019666526851454622678919894322077210967279632616357387629541939299545881876 : Int) * 918110563283 * 134048017558041927491351845667885624967138266207775784442662887164380545128797831717764933291321440823268126338418730076435 := rfl
  have hBridge22 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0) = N3.frac (-24640501233958348449631370904508535596969571095380175454654019666526851454622678919894322077210967279632616357387629541939299545881876) (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24640501233958348449631370904508535596969571095380175454654019666526851454622678919894322077210967279632616357387629541939299545881876 : Int) * (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) = (-49281002467916696899262741809017071193939142190760350909308039333053702909245357839788644154421934559265232714775259083878599091763752 : Int) * 1 * 123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) = N3.frac (-49281002467916696899262741809017071193939142190760350909308039333053702909245357839788644154421934559265232714775259083878599091763752) (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329332654216186447320980447490376306358517439628606650184753626907785639907579015889553664224038523842160521551798824008032727375417124680761262822905060963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181401064493 : Int) * (1269632336358319545287432239239437249659960292036490297964283901430389750456562756599706176175524096537002694615787443665769377674705201 : Int) * (329332654216186447320980447490376306358517439628606650184753626907785639907579015889553664224038523842160521551798824008032727375417124680761262822905060963 : Int) = (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 918110563283 * 358706965573461522262968274649897786474542898877758592787640049348700833912414838312169887301138093687239758985661482052995972288382509899462961 := rfl
  have hBridge32 : ((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) = N3.frac (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093) (329332654216186447320980447490376306358517439628606650184753626907785639907579015889553664224038523842160521551798824008032727375417124680761262822905060963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (918110563283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-181401064493 : Int) * (-181401064493 : Int) * (842927006411827547738089 : Int) = (32906346199193545347049 : Int) * 918110563283 * 918110563283 := rfl
  have hBridge37 : (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) = N3.frac (32906346199193545347049) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G035082E2LogY ^ 2) = (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogY) := pow_two q11EdgeS000G035082E2LogY
  have hBridge39 : (q11EdgeS000G035082E2LogY ^ 2) = N3.frac (32906346199193545347049) (842927006411827547738089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 842927006411827547738089 - (32906346199193545347049 : Int) * 1) * (842927006411827547738089 : Int) = (810020660212634002391040 : Int) * 1 * 842927006411827547738089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2)) = N3.frac (810020660212634002391040) (842927006411827547738089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (329332654216186447320980447490376306358517439628606650184753626907785639907579015889553664224038523842160521551798824008032727375417124680761262822905060963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (842927006411827547738089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (316476102875556548203772133856755762382771388222303384952633366255862298504070403293699249879218431885291196321716649405541190324527319221074800078938439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (810020660212634002391040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 842927006411827547738089 * (316476102875556548203772133856755762382771388222303384952633366255862298504070403293699249879218431885291196321716649405541190324527319221074800078938439680 : Int) = (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 329332654216186447320980447490376306358517439628606650184753626907785639907579015889553664224038523842160521551798824008032727375417124680761262822905060963 * (810020660212634002391040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))) = N3.frac (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093) (316476102875556548203772133856755762382771388222303384952633366255862298504070403293699249879218431885291196321716649405541190324527319221074800078938439680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (316476102875556548203772133856755762382771388222303384952633366255862298504070403293699249879218431885291196321716649405541190324527319221074800078938439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * (158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 : Int) = (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 1 * 316476102875556548203772133856755762382771388222303384952633366255862298504070403293699249879218431885291196321716649405541190324527319221074800078938439680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2)))) = N3.frac (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093) (158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS000G035082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS000G035082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS000G035082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS000G035082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((736709498791 : Int) * 549755813888 - (368354749395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (736709498790 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (368354749395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (736709498790 : Int) = (1 : Int) * 1099511627776 * (368354749395 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) / q11EdgeS000G035082E2LogDown) = N3.frac (1) (736709498790) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-49281002467916696899262741809017071193939142190760350909308039333053702909245357839788644154421934559265232714775259083878599091763752 : Int) * 158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 - (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105) * (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) = (-1330621010003310085398029867858045685425894932635712278150663013288530040216894183881005286955869601119680876894994492986958169297722288813757097206594142689 : Int) * 123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 * 158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) = N3.frac (-1330621010003310085398029867858045685425894932635712278150663013288530040216894183881005286955869601119680876894994492986958169297722288813757097206594142689) (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G035082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1330621010003310085398029867858045685425894932635712278150663013288530040216894183881005286955869601119680876894994492986958169297722288813757097206594142689 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) * (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Int) = (-566222753227417539633251716261153763838630291727520635486877132372020962791885910651475196916137033459067232194813249905275729932905897823906117042406823912985928961126929 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogK : Rat) * L2.hi)) = N3.frac (-566222753227417539633251716261153763838630291727520635486877132372020962791885910651475196916137033459067232194813249905275729932905897823906117042406823912985928961126929) (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-49281002467916696899262741809017071193939142190760350909308039333053702909245357839788644154421934559265232714775259083878599091763752 : Int) * 158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 + (230312657330133792591787929852640561794592999255530490850387850613935786072697116805045161449266666723984383766913241924393835216033672541363528093 : Int) * 123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105) * (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) = (-1330621000330178477532410579002952631614991337262806309418382397572240314431591168827726381143972820250480874487650374776602008473181209740342850469325962783 : Int) * 123070900907183348195616086137284154482197801952565029769220411550968492901967179063026206381880047169665850725505628553993271494536105 * 158238051437778274101886066928377881191385694111151692476316683127931149252035201646849624939609215942645598160858324702770595162263659610537400039469219840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) = N3.frac (-1330621000330178477532410579002952631614991337262806309418382397572240314431591168827726381143972820250480874487650374776602008473181209740342850469325962783) (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (736709498790 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1330621000330178477532410579002952631614991337262806309418382397572240314431591168827726381143972820250480874487650374776602008473181209740342850469325962783 : Int) * 736709498790 + (1 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) * (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) = (-1330621000325667881312800047060757843770458819632853871030419929338238666687360168813728666642502326561297972816493876070561990999446170838812554032707534367 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 * 736709498790 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) / q11EdgeS000G035082E2LogDown)) = N3.frac (-1330621000325667881312800047060757843770458819632853871030419929338238666687360168813728666642502326561297972816493876070561990999446170838812554032707534367) (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G035082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1330621000325667881312800047060757843770458819632853871030419929338238666687360168813728666642502326561297972816493876070561990999446170838812554032707534367 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640) * (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Int) = (-566222752304485658292092294439781299738010467526523256362208888667896536463842991897026332114543944066638777955352857526851343582175748782495584265507325733965755811859951 : Int) * 3322999080193343756139607405495935505019099576334185542002650345686554134292739234583842123731793534795557561378024818758182498407536851821285400828853616640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) / q11EdgeS000G035082E2LogDown)) + ((q11EdgeS000G035082E2LogK : Rat) * L2.lo)) = N3.frac (-566222752304485658292092294439781299738010467526523256362208888667896536463842991897026332114543944066638777955352857526851343582175748782495584265507325733965755811859951) (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1964521725223 : Int) * 316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 ≤ (-566222753227417539633251716261153763838630291727520635486877132372020962791885910651475196916137033459067232194813249905275729932905897823906117042406823912985928961126929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269390913870363701446326694956237472021602013711370746130966581115170610539886704962652179929706620140366232911818745922720914245537416594763931311463367829667862020096 rfl
  have hInt115 : (-566222753227417539633251716261153763838630291727520635486877132372020962791885910651475196916137033459067232194813249905275729932905897823906117042406823912985928961126929 : Int) * 1099511627776 < ((-1964521725223 : Int)+1) * 316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315636496708328099370339352692702406729171213417328967961092004923721306124836398331490797425229436331401301836739290831082903705003506221757191561552536632170332137979903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogK : Rat) * L2.hi))) = N3.frac (-1964521725223) 1099511627776 := root129_rdn_cert (-1964521725223 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1964521722020 : Int)-1) * 316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 < (-566222752304485658292092294439781299738010467526523256362208888667896536463842991897026332114543944066638777955352857526851343582175748782495584265507325733965755811859951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42952404418669481779953637068604263026213515896329501315087924883376820029864979735986012322042546232343323091120171799135308719188732013801968952801895459732869846401023 rfl
  have hInt119 : (-566222752304485658292092294439781299738010467526523256362208888667896536463842991897026332114543944066638777955352857526851343582175748782495584265507325733965755811859951 : Int) * 1099511627776 ≤ (-1964521722020 : Int) * 316905887622198463071785679387658644201192815431040338707222971504836476735376285036453449605159142951541668069651109577005624619249043638351955492864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273953483203528981291832042319054381174979299534710837392135046621459656705511305300467437283116596719198344978530937777870315900060311624549986540062104540267130153598976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) / q11EdgeS000G035082E2LogDown)) + ((q11EdgeS000G035082E2LogK : Rat) * L2.lo))) = N3.frac (-1964521722020) 1099511627776 := root129_rup_cert (-1964521722020 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G035082E2LogPositive.lo = N3.frac (-1964521725223) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G035082E2LogPositive.hi = N3.frac (-491130430505) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1964521725223 : Int) * 1099511627776 = (-1964521725223 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogK : Rat) * L2.hi))) = q11EdgeS000G035082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1964521722020 : Int) * 274877906944 = (-491130430505 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G035082E2LogY * q11EdgeS000G035082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS000G035082E2LogY) * q11EdgeS000G035082E2LogP6) / ((1 : Rat) - (q11EdgeS000G035082E2LogY ^ 2))))) + ((q11EdgeS000G035082E2LogUp - q11EdgeS000G035082E2LogDown) / q11EdgeS000G035082E2LogDown)) + ((q11EdgeS000G035082E2LogK : Rat) * L2.lo))) = q11EdgeS000G035082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G035082E2LogValue : QI := ⟨((-1964521725223 : Rat) / 1099511627776), ((-491130430505 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082E2LogValue_exact : logI q11EdgeS000G035082E2LogArgument = q11EdgeS000G035082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082E2LogArgument q11EdgeS000G035082E2LogK q11EdgeS000G035082E2LogPositive q11EdgeS000G035082E2LogValue q11EdgeS000G035082E2LogK_exact q11EdgeS000G035082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2LogArgument = N3.frac (419392334145146421758884337088322944641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (419392334145146421758884337088322944641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419392334145146421758884337088322944640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082E2LogPositive.lo = N3.frac (-1964521725223) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082E2LogPositive.hi = N3.frac (-491130430505) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G035082E2LogValue.lo = N3.frac (-1964521725223) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082E2LogValue.hi = N3.frac (-491130430505) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1964521725223 : Int) * 1099511627776 = (-1964521725223 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082E2LogPositive.lo = q11EdgeS000G035082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-491130430505 : Int) * 274877906944 = (-491130430505 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G035082E2LogPositive.hi = q11EdgeS000G035082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082E2AtanMagnitude : Rat := ((20240255615026616129 : Rat) / 3118394905000000000)
def q11EdgeS000G035082E2AtanReduced : Rat := ((3118394905000000000 : Rat) / 20240255615026616129)
def q11EdgeS000G035082E2AtanRatio : Rat := ((-7766675995026616129 : Rat) / 84079417365106464516)
def q11EdgeS000G035082E2AtanDown : Rat := ((-101565291879 : Rat) / 1099511627776)
def q11EdgeS000G035082E2AtanUp : Rat := ((-50782645939 : Rat) / 549755813888)
def q11EdgeS000G035082E2AtanIndex : Nat := 1
theorem q11EdgeS000G035082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082E2AtanArgument = q11EdgeS000G035082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082E2AtanArgument = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (20240255615026616129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20240255615026616129 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082E2AtanMagnitude = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20240255615026616129 : Int) * 3118394905000000000 = (20240255615026616129 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082E2AtanArgument = q11EdgeS000G035082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082E2AtanMagnitude = q11EdgeS000G035082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G035082E2AtanMagnitude = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (20240255615026616129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17121860710026616128 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (20240255615026616129 : Int) = (3118394905000000000 : Int) * 1 * (20240255615026616129 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082E2AtanMagnitude) = N3.frac (3118394905000000000) (20240255615026616129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082E2AtanReduced = N3.frac (3118394905000000000) (20240255615026616129) := rfl
  have hInt14 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 20240255615026616129 = (3118394905000000000 : Int) * 20240255615026616129 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082E2AtanMagnitude) = q11EdgeS000G035082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082E2AtanIndex_exact : atIdx q11EdgeS000G035082E2AtanReduced = q11EdgeS000G035082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G035082E2AtanReduced = N3.frac (3118394905000000000) (20240255615026616129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (20240255615026616129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20240255615026616128 rfl
  have hInt12 : (1 : Int) * 20240255615026616129 ≤ (3118394905000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4706903624973383871 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS000G035082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (20240255615026616129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20240255615026616128 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3118394905000000000 : Int) * 8 < (3 : Int) * 20240255615026616129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35773607605079848386 rfl
  have hBridge25 : q11EdgeS000G035082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS000G035082E2AtanIndex]
theorem q11EdgeS000G035082E2AtanRatio_exact : (q11EdgeS000G035082E2AtanReduced - (q11EdgeS000G035082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082E2AtanReduced * ((q11EdgeS000G035082E2AtanIndex : Rat) / 4)) = q11EdgeS000G035082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G035082E2AtanReduced = N3.frac (3118394905000000000) (20240255615026616129) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS000G035082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS000G035082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS000G035082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80961022460106464516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 4 - (1 : Int) * 20240255615026616129) * (80961022460106464516 : Int) = (-7766675995026616129 : Int) * 20240255615026616129 * 4 := rfl
  have hBridge16 : (q11EdgeS000G035082E2AtanReduced - ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7766675995026616129) (80961022460106464516) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (1 : Int) * (20240255615026616129 : Int) = (779598726250000000 : Int) * 20240255615026616129 * 4 := rfl
  have hBridge22 : (q11EdgeS000G035082E2AtanReduced * ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (779598726250000000) (20240255615026616129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 20240255615026616129 + (779598726250000000 : Int) * 1) * (20240255615026616129 : Int) = (21019854341276616129 : Int) * 1 * 20240255615026616129 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082E2AtanReduced * ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (21019854341276616129) (20240255615026616129) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (80961022460106464516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (20240255615026616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84079417365106464516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21019854341276616129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7766675995026616129 : Int) * 20240255615026616129 * (84079417365106464516 : Int) = (-7766675995026616129 : Int) * 80961022460106464516 * (21019854341276616129 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082E2AtanReduced - ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082E2AtanReduced * ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7766675995026616129) (84079417365106464516) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082E2AtanRatio = N3.frac (-7766675995026616129) (84079417365106464516) := rfl
  have hInt35 : (84079417365106464516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (84079417365106464516 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7766675995026616129 : Int) * 84079417365106464516 = (-7766675995026616129 : Int) * 84079417365106464516 := rfl
  have hBridge38 : ((q11EdgeS000G035082E2AtanReduced - ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082E2AtanReduced * ((q11EdgeS000G035082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082E2AtanDown_exact : rdn q11EdgeS000G035082E2AtanRatio = q11EdgeS000G035082E2AtanDown := by
  have hBridge1 : q11EdgeS000G035082E2AtanRatio = N3.frac (-7766675995026616129) (84079417365106464516) := rfl
  have hInt2 : 0 < (84079417365106464516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-101565291879 : Int) * 84079417365106464516 ≤ (-7766675995026616129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2799998035410466460 rfl
  have hInt4 : (-7766675995026616129 : Int) * 1099511627776 < ((-101565291879 : Int)+1) * 84079417365106464516 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81279419329695998055 rfl
  have hBridge5 : (rdn q11EdgeS000G035082E2AtanRatio) = N3.frac (-101565291879) 1099511627776 := root129_rdn_cert (-101565291879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101565291879 : Int) * 1099511627776 = (-101565291879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082E2AtanRatio) = q11EdgeS000G035082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082E2AtanUp_exact : rup q11EdgeS000G035082E2AtanRatio = q11EdgeS000G035082E2AtanUp := by
  have hBridge1 : q11EdgeS000G035082E2AtanRatio = N3.frac (-7766675995026616129) (84079417365106464516) := rfl
  have hInt2 : 0 < (84079417365106464516 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-101565291878 : Int)-1) * 84079417365106464516 < (-7766675995026616129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2799998035410466459 rfl
  have hInt4 : (-7766675995026616129 : Int) * 1099511627776 ≤ (-101565291878 : Int) * 84079417365106464516 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81279419329695998056 rfl
  have hBridge5 : (rup q11EdgeS000G035082E2AtanRatio) = N3.frac (-101565291878) 1099511627776 := root129_rup_cert (-101565291878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082E2AtanUp = N3.frac (-50782645939) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-101565291878 : Int) * 549755813888 = (-50782645939 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082E2AtanRatio) = q11EdgeS000G035082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082E2AtanH0 : Rat := ((991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G035082E2AtanH1 : Rat := ((818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G035082E2AtanH2 : Rat := ((135223501272855844394113961226378028628124303842445198352317391795265450477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G035082E2AtanH3 : Rat := ((15970569243863464617838675425650415880190420201255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G035082E2AtanH4 : Rat := ((13205344439130722751612167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082E2AtanP1 : Rat := ((10315508514466463350641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082E2AtanP2 : Rat := ((106409715912030101526229993772439228515110881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082E2AtanP3 : Rat := ((1097670330512504019943192389440140491139102436822248526650897424721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082E2AtanP4 : Rat := ((11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082E2AtanP5 : Rat := ((116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082E2AtanP6 : Rat := ((1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082E2AtanH6_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 6 0 = q11EdgeS000G035082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082E2AtanH5_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 5 1 = q11EdgeS000G035082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10315508514466463350641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH6)) = q11EdgeS000G035082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 5 0 q11EdgeS000G035082E2AtanH6 q11EdgeS000G035082E2AtanH5 q11EdgeS000G035082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1e258e1af5ef305f : q11EdgeS000G035082E2AtanH4 = N3.frac (13205344439130722751612167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanH4_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 4 2 = q11EdgeS000G035082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH4 = N3.frac (13205344439130722751612167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e258e1af5ef305f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10315508514466463350641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10315508514466463350641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH5) = N3.frac (-10315508514466463350641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10315508514466463350641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13205344439130722751612167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH5)) = N3.frac (13205344439130722751612167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13205344439130722751612167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13205344439130722751612167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH5)) = q11EdgeS000G035082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 4 1 q11EdgeS000G035082E2AtanH5 q11EdgeS000G035082E2AtanH4 q11EdgeS000G035082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d8b5eed0a3f115f2 : q11EdgeS000G035082E2AtanH3 = N3.frac (15970569243863464617838675425650415880190420201255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanH3_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 3 3 = q11EdgeS000G035082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH3 = N3.frac (15970569243863464617838675425650415880190420201255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8b5eed0a3f115f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH4 = N3.frac (13205344439130722751612167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1e258e1af5ef305f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10315508514466463350641 : Int) * (13205344439130722751612167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15135538110923926057408247746956762289262538783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH4) = N3.frac (-15135538110923926057408247746956762289262538783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15135538110923926057408247746956762289262538783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15970569243863464617838675425650415880190420201255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH4)) = N3.frac (15970569243863464617838675425650415880190420201255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15970569243863464617838675425650415880190420201255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15970569243863464617838675425650415880190420201255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH4)) = q11EdgeS000G035082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 3 2 q11EdgeS000G035082E2AtanH4 q11EdgeS000G035082E2AtanH3 q11EdgeS000G035082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e435a7f1547c6685 : q11EdgeS000G035082E2AtanH2 = N3.frac (135223501272855844394113961226378028628124303842445198352317391795265450477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanH2_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 2 4 = q11EdgeS000G035082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH2 = N3.frac (135223501272855844394113961226378028628124303842445198352317391795265450477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e435a7f1547c6685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH3 = N3.frac (15970569243863464617838675425650415880190420201255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d8b5eed0a3f115f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10315508514466463350641 : Int) * (15970569243863464617838675425650415880190420201255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-164744543015949796759989266165339418118391243395492284609257140853254455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH3) = N3.frac (-164744543015949796759989266165339418118391243395492284609257140853254455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-164744543015949796759989266165339418118391243395492284609257140853254455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135223501272855844394113961226378028628124303842445198352317391795265450477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH3)) = N3.frac (135223501272855844394113961226378028628124303842445198352317391795265450477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135223501272855844394113961226378028628124303842445198352317391795265450477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135223501272855844394113961226378028628124303842445198352317391795265450477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH3)) = q11EdgeS000G035082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 2 3 q11EdgeS000G035082E2AtanH3 q11EdgeS000G035082E2AtanH2 q11EdgeS000G035082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c2505ec5c60d32d9 : q11EdgeS000G035082E2AtanH1 = N3.frac (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanH1_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 1 5 = q11EdgeS000G035082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH1 = N3.frac (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2505ec5c60d32d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH2 = N3.frac (135223501272855844394113961226378028628124303842445198352317391795265450477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e435a7f1547c6685
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10315508514466463350641 : Int) * (135223501272855844394113961226378028628124303842445198352317391795265450477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1394899178736111107431285604076026150588005448883445441519141364872178322269456345487525671705757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH2) = N3.frac (-1394899178736111107431285604076026150588005448883445441519141364872178322269456345487525671705757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1394899178736111107431285604076026150588005448883445441519141364872178322269456345487525671705757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH2)) = N3.frac (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH2)) = q11EdgeS000G035082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 1 4 q11EdgeS000G035082E2AtanH2 q11EdgeS000G035082E2AtanH1 q11EdgeS000G035082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c211586b34501ea1 : q11EdgeS000G035082E2AtanH0 = N3.frac (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanH0_exact : hsum (-q11EdgeS000G035082E2AtanDown ^ 2) 0 6 = q11EdgeS000G035082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge8 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (-10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082E2AtanH0 = N3.frac (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c211586b34501ea1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082E2AtanH1 = N3.frac (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2505ec5c60d32d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10315508514466463350641 : Int) * (818170311293342048399789500063049485670277224760660980105053594916938059458738242722377826455464489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2813280937476715572194370332613216902917855350866946394182157847619217338406363275933155510237534357527779374700976962483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH1) = N3.frac (-2813280937476715572194370332613216902917855350866946394182157847619217338406363275933155510237534357527779374700976962483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2813280937476715572194370332613216902917855350866946394182157847619217338406363275933155510237534357527779374700976962483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH1)) = N3.frac (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082E2AtanDown ^ 2)) * q11EdgeS000G035082E2AtanH1)) = q11EdgeS000G035082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082E2AtanDown ^ 2) 0 5 q11EdgeS000G035082E2AtanH1 q11EdgeS000G035082E2AtanH0 q11EdgeS000G035082E2AtanH1_exact hBridge33
theorem q11EdgeS000G035082E2AtanP0_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e348a3f9462e44e : q11EdgeS000G035082E2AtanP1 = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP1_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP1 = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e348a3f9462e44e
  have hBridge2 : q11EdgeS000G035082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP0 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10315508514466463350641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10315508514466463350641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP0 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 0 q11EdgeS000G035082E2AtanP0 q11EdgeS000G035082E2AtanP1 q11EdgeS000G035082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fa1d163203683e1 : q11EdgeS000G035082E2AtanP2 = N3.frac (106409715912030101526229993772439228515110881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP2_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP2 = N3.frac (106409715912030101526229993772439228515110881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fa1d163203683e1
  have hBridge2 : q11EdgeS000G035082E2AtanP1 = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e348a3f9462e44e
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10315508514466463350641 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (106409715912030101526229993772439228515110881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP1 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (106409715912030101526229993772439228515110881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106409715912030101526229993772439228515110881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (106409715912030101526229993772439228515110881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP1 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 1 q11EdgeS000G035082E2AtanP1 q11EdgeS000G035082E2AtanP2 q11EdgeS000G035082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d3928a34e9e41ff3 : q11EdgeS000G035082E2AtanP3 = N3.frac (1097670330512504019943192389440140491139102436822248526650897424721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP3_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP3 = N3.frac (1097670330512504019943192389440140491139102436822248526650897424721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3928a34e9e41ff3
  have hBridge2 : q11EdgeS000G035082E2AtanP2 = N3.frac (106409715912030101526229993772439228515110881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fa1d163203683e1
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106409715912030101526229993772439228515110881 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1097670330512504019943192389440140491139102436822248526650897424721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP2 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (1097670330512504019943192389440140491139102436822248526650897424721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1097670330512504019943192389440140491139102436822248526650897424721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1097670330512504019943192389440140491139102436822248526650897424721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP2 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 2 q11EdgeS000G035082E2AtanP2 q11EdgeS000G035082E2AtanP3 q11EdgeS000G035082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d319a0a48586b02 : q11EdgeS000G035082E2AtanP4 = N3.frac (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP4_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP4 = N3.frac (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d319a0a48586b02
  have hBridge2 : q11EdgeS000G035082E2AtanP3 = N3.frac (1097670330512504019943192389440140491139102436822248526650897424721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d3928a34e9e41ff3
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1097670330512504019943192389440140491139102436822248526650897424721 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP3 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP3 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 3 q11EdgeS000G035082E2AtanP3 q11EdgeS000G035082E2AtanP4 q11EdgeS000G035082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6d076034de30ed51 : q11EdgeS000G035082E2AtanP5 = N3.frac (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP5_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP5 = N3.frac (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d076034de30ed51
  have hBridge2 : q11EdgeS000G035082E2AtanP4 = N3.frac (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d319a0a48586b02
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11323027640478952181453303413499456338157891624956572874784722354727352773418955724596161 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP4 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP4 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 4 q11EdgeS000G035082E2AtanP4 q11EdgeS000G035082E2AtanP5 q11EdgeS000G035082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_229cd9a44be51878 : q11EdgeS000G035082E2AtanP6 = N3.frac (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanP6_exact : (q11EdgeS000G035082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G035082E2AtanP6 = N3.frac (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_229cd9a44be51878
  have hBridge2 : q11EdgeS000G035082E2AtanP5 = N3.frac (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6d076034de30ed51
  have hBridge3 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-101565291879 : Int) * (-101565291879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10315508514466463350641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082E2AtanDown ^ 2) = (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanDown) := pow_two q11EdgeS000G035082E2AtanDown
  have hBridge10 : (q11EdgeS000G035082E2AtanDown ^ 2) = N3.frac (10315508514466463350641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116802788034899739678158892611976428517777953248257836839176654486604511014027767006761768175773107276665489201 : Int) * (10315508514466463350641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082E2AtanP5 * (q11EdgeS000G035082E2AtanDown ^ 2)) = N3.frac (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082E2AtanP5 * (q11EdgeS000G035082E2AtanDown ^ 2)) = q11EdgeS000G035082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082E2AtanDown ^ 2) 5 q11EdgeS000G035082E2AtanP5 q11EdgeS000G035082E2AtanP6 q11EdgeS000G035082E2AtanP5_exact hBridge19
def q11EdgeS000G035082E2AtanSeries : QI := ⟨((-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119 : Rat) / (5005 * 2 ^ 520)), ((-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G035082E2AtanShifted : QI := ⟨((250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G035082E2AtanPositive : QI := ⟨((2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS000G035082E2AtanValue : QI := ⟨((779514910505 : Rat) / 549755813888), ((389757455253 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_fe2428fb9316dbd1 : q11EdgeS000G035082E2AtanSeries.lo = N3.frac (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_792b478497ef40d8 : q11EdgeS000G035082E2AtanSeries.hi = N3.frac (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanSeries_exact : atser q11EdgeS000G035082E2AtanRatio = q11EdgeS000G035082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082E2AtanRatio q11EdgeS000G035082E2AtanDown q11EdgeS000G035082E2AtanUp q11EdgeS000G035082E2AtanH0 q11EdgeS000G035082E2AtanP6 q11EdgeS000G035082E2AtanSeries
    q11EdgeS000G035082E2AtanDown_exact q11EdgeS000G035082E2AtanUp_exact q11EdgeS000G035082E2AtanH0_exact q11EdgeS000G035082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2AtanDown = N3.frac (-101565291879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082E2AtanUp = N3.frac (-50782645939) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G035082E2AtanH0 = N3.frac (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c211586b34501ea1
  have hBridge7 : q11EdgeS000G035082E2AtanP6 = N3.frac (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_229cd9a44be51878
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-101565291879 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101565291878 rfl
  have hBridge11 : q11EdgeS000G035082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-101565291879 : Int) * (991352922125983091445334510888546354714018874888384106045621694420530117138077496656480305502615530745294941834806807987277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-100687048890825029892464147571186914154550794601153915277188055883835687117038901092837068825188236178064379173394481254804097023423483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) = N3.frac (-100687048890825029892464147571186914154550794601153915277188055883835687117038901092837068825188236178064379173394481254804097023423483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS000G035082E2AtanDown) = N3.frac (101565291879) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-101565291879) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (101565291879 : Int) * (1204880154487429813657401513198427198756223502225612800889971028374494159223536509849288095937867102331207013243743880000429861927841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) = N3.frac (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat)) = N3.frac (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-100687048890825029892464147571186914154550794601153915277188055883835687117038901092837068825188236178064379173394481254804097023423483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) - (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat))) = N3.frac (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-100687048890825029892464147571186914154550794601153915277188055883835687117038901092837068825188236178064379173394481254804097023423483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (122374004569730420660640565196694529285408185771303970232028618460709290200519185629455903764289626496981001630472665742963609572168840801303239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1582401250363898437961834136291439120358483682411597593396197800349781479173321828975798376904746094044210347891168527806758316465805721254110452361671364156089 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) + (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat))) = N3.frac (-1582401250363898437961834136291439120358483682411597593396197800349781479173321828975798376904746094044210347891168527806758316465805721254110452361671364156089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-50782645939 : Int) * 1099511627776 - (-101565291879 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS000G035082E2AtanUp - q11EdgeS000G035082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1582401250363898437961834136291439120358483682411597593396197800349781479173321828975798376904746094044210347891168527806758316465805721254110452361671364156089 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) + (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G035082E2AtanUp - q11EdgeS000G035082E2AtanDown)) = N3.frac (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS000G035082E2AtanSeries.lo = N3.frac (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe2428fb9316dbd1
  have hBridge53 : q11EdgeS000G035082E2AtanSeries.hi = N3.frac (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_792b478497ef40d8
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) - (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat))) = q11EdgeS000G035082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS000G035082E2AtanDown * q11EdgeS000G035082E2AtanH0) + (((-q11EdgeS000G035082E2AtanDown) * q11EdgeS000G035082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G035082E2AtanUp - q11EdgeS000G035082E2AtanDown)) = q11EdgeS000G035082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_29950caf281adab1 : q11EdgeS000G035082E2AtanShifted.lo = N3.frac (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1adba377b9bf6067 : q11EdgeS000G035082E2AtanShifted.hi = N3.frac (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanShifted_exact : atanS q11EdgeS000G035082E2AtanReduced = q11EdgeS000G035082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082E2AtanReduced q11EdgeS000G035082E2AtanRatio q11EdgeS000G035082E2AtanIndex q11EdgeS000G035082E2AtanSeries q11EdgeS000G035082E2AtanShifted
    q11EdgeS000G035082E2AtanIndex_exact q11EdgeS000G035082E2AtanRatio_exact q11EdgeS000G035082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G035082E2AtanSeries.lo = N3.frac (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe2428fb9316dbd1
  have hBridge9 : q11EdgeS000G035082E2AtanSeries.hi = N3.frac (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_792b478497ef40d8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1582401250363992665945352828715347813593685137199147357699241704406860141209536575129252776677680775090108850903571203178013780418427803233481022369088367650119 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS000G035082E2AtanSeries.lo) = N3.frac (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1582401250348274086467502595173374226223368885051325859692159619739731398590396843423005449976043961998377570575513594016495676318214004135835614493713381825209 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS000G035082E2AtanSeries.hi) = N3.frac (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS000G035082E2AtanShifted.lo = N3.frac (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29950caf281adab1
  have hBridge21 : q11EdgeS000G035082E2AtanShifted.hi = N3.frac (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adba377b9bf6067
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS000G035082E2AtanSeries.lo) = q11EdgeS000G035082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS000G035082E2AtanSeries.hi) = q11EdgeS000G035082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS000G035082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_82cad6ee5d7268a0 : q11EdgeS000G035082E2AtanPositive.lo = N3.frac (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2b11d9216d381a4 : q11EdgeS000G035082E2AtanPositive.hi = N3.frac (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082E2AtanPositive_exact : atanP q11EdgeS000G035082E2AtanMagnitude = q11EdgeS000G035082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082E2AtanMagnitude q11EdgeS000G035082E2AtanReduced q11EdgeS000G035082E2AtanShifted q11EdgeS000G035082E2AtanPositive
    q11EdgeS000G035082E2AtanReduced_exact q11EdgeS000G035082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2AtanMagnitude = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (20240255615026616129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17121860710026616128 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082E2AtanShifted.lo = N3.frac (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29950caf281adab1
  have hBridge24 : q11EdgeS000G035082E2AtanShifted.hi = N3.frac (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1adba377b9bf6067
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (250446839864093663552827695369039389144888175416291318206636222183396648327768466994287759168324536816916897379581151445386194180014262415227815019835628798308225619088424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082E2AtanShifted.hi) = N3.frac (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (250446839862594622995709418216889493572817036495772073911562178113692021653768773951583084415655957559657081083044878518180205092077082774255562801082427539916660962678489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082E2AtanShifted.lo) = N3.frac (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082E2AtanPositive.lo = N3.frac (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82cad6ee5d7268a0
  have hBridge46 : q11EdgeS000G035082E2AtanPositive.hi = N3.frac (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b11d9216d381a4
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082E2AtanShifted.hi) = q11EdgeS000G035082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082E2AtanShifted.lo) = q11EdgeS000G035082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082E2AtanValue_exact : atanI q11EdgeS000G035082E2AtanArgument = q11EdgeS000G035082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082E2AtanArgument q11EdgeS000G035082E2AtanMagnitude q11EdgeS000G035082E2AtanPositive q11EdgeS000G035082E2AtanValue
    q11EdgeS000G035082E2AtanMagnitude_exact q11EdgeS000G035082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2AtanArgument = N3.frac (20240255615026616129) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (20240255615026616129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20240255615026616129 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082E2AtanPositive.lo = N3.frac (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82cad6ee5d7268a0
  have hBridge10 : q11EdgeS000G035082E2AtanPositive.hi = N3.frac (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2b11d9216d381a4
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1559029821010 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195898656564492662316149018710564383290810080745683729423068334111779418748456327579057809749278056646514314822379981541117962274537854702926777979325419030328577462766665728 rfl
  have hInt13 : (2323039046631517106444168818838227106069493248353922743780895147446894146581642827740001790576107391126047194397958081266861496426622637074450381866677142773190098795594466153 : Int) * 1099511627776 < ((1559029821010 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1442433342687526343625452424551648992393619263298870197713318995620335546352083287140018871459836974007504470583463833998995274626677784520264150079157268969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS000G035082E2AtanPositive.lo) = N3.frac (1559029821010) 1099511627776 := root129_rdn_cert (1559029821010 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1559029821012 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 205779189378657888371068032231401778164058200168527286655211785695168503925374768315579623917892161131814382251135246823215550485913464412995386723278613379257458715938258943 rfl
  have hInt17 : (2323039046633016147009478755986637096671272394490753054954391338236821542891324457431367040154278668456902394100539929347337579441589035793123200269936422227697618092296813719 : Int) * 1099511627776 ≤ (1559029821012 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1432552809873361117570533411030811597520371143876026640481175544036946461175164846403497057291222869522204403154708568716897686415302174810195541335204074620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS000G035082E2AtanPositive.hi) = N3.frac (1559029821012) 1099511627776 := root129_rup_cert (1559029821012 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082E2AtanValue.lo = N3.frac (779514910505) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082E2AtanValue.hi = N3.frac (389757455253) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1559029821010 : Int) * 549755813888 = (779514910505 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082E2AtanPositive.lo) = q11EdgeS000G035082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1559029821012 : Int) * 274877906944 = (389757455253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082E2AtanPositive.hi) = q11EdgeS000G035082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082E2 : EV := ⟨⟨((-744926192761 : Rat) / 1099511627776), ((-46557887007 : Rat) / 68719476736)⟩, ⟨((-1964521725223 : Rat) / 2199023255552), ((-491130430505 : Rat) / 549755813888)⟩, ⟨((779514910505 : Rat) / 549755813888), ((389757455253 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G035082E2AtU_exact : edge q11EdgeS000G035082E2U q11EdgeS000G035082Y = q11EdgeS000G035082E2 := by
  refine q11Edge082_exact q11EdgeS000G035082E2U q11EdgeS000G035082Y q11EdgeS000G035082E2LogArgument q11EdgeS000G035082E2AtanArgument q11EdgeS000G035082E2LogValue q11EdgeS000G035082E2AtanValue q11EdgeS000G035082E2
    q11EdgeS000G035082E2LogArgument_exact q11EdgeS000G035082E2AtanArgument_exact q11EdgeS000G035082E2LogValue_exact q11EdgeS000G035082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082E2U = N3.frac (20240255615026616129) (50037086961665605000) := rfl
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
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (20240255615026616129 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20240255615026616129 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082E2LogValue.lo = N3.frac (-1964521725223) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082E2LogValue.hi = N3.frac (-491130430505) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1964521725223 : Int) * (2199023255552 : Int) = (-1964521725223 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) = N3.frac (-1964521725223) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-491130430505 : Int) * (549755813888 : Int) = (-491130430505 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) = N3.frac (-491130430505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082E2AtanValue.lo = N3.frac (779514910505) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082E2AtanValue.hi = N3.frac (389757455253) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1964521725223 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4163544980775 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4163544980775) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (20240255615026616129 : Int) * (-4163544980775 : Int) * (4401308714751217237259347558400 : Int) = (-3370848587021883130077224396799 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) - (1 : Rat))) = N3.frac (-3370848587021883130077224396799) (4401308714751217237259347558400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5056650637352041862660096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (779514910505 : Int) * (5056650637352041862660096 : Int) = (446844728913662311953125 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.lo) = N3.frac (446844728913662311953125) (5056650637352041862660096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5056650637352041862660096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4401308714751217237259347558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3370848587021883130077224396799 : Int) * 5056650637352041862660096 + (446844728913662311953125 : Int) * 4401308714751217237259347558400) * (4401308714751217237259347558400 : Int) = (-2981914934975431453753224396799 : Int) * 4401308714751217237259347558400 * 5056650637352041862660096 := rfl
  have hBridge57 : ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.lo)) = N3.frac (-2981914934975431453753224396799) (4401308714751217237259347558400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-491130430505 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-1040886244393 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1040886244393) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (20240255615026616129 : Int) * (-1040886244393 : Int) * (27508179467195107732870922240000 : Int) = (-21067803652679384879250089614697 : Int) * 50037086961665605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) - (1 : Rat))) = N3.frac (-21067803652679384879250089614697) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (389757455253 : Int) * (42981530417492355832610816 : Int) = (3798180195771002143640625 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.hi) = N3.frac (3798180195771002143640625) (42981530417492355832610816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-21067803652679384879250089614697 : Int) * 42981530417492355832610816 + (3798180195771002143640625 : Int) * 27508179467195107732870922240000) * (27508179467195107732870922240000 : Int) = (-18636968327385943507320089614697 : Int) * 27508179467195107732870922240000 * 42981530417492355832610816 := rfl
  have hBridge77 : ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.hi)) = N3.frac (-18636968327385943507320089614697) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4401308714751217237259347558400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-744926192761 : Int) * 4401308714751217237259347558400 ≤ (-2981914934975431453753224396799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032583557924789504708890853376 rfl
  have hInt80 : (-2981914934975431453753224396799 : Int) * 1099511627776 < ((-744926192761 : Int)+1) * 4401308714751217237259347558400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3368725156826427732550456705023 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.lo))) = N3.frac (-744926192761) 1099511627776 := root129_rdn_cert (-744926192761 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27508179467195107732870922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-744926192112 : Int)-1) * 27508179467195107732870922240000 < (-18636968327385943507320089614697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4789979555246201864033170096127 rfl
  have hInt84 : (-18636968327385943507320089614697 : Int) * 1099511627776 ≤ (-744926192112 : Int) * 27508179467195107732870922240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22718199911948905868837752143872 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.hi))) = N3.frac (-744926192112) 1099511627776 := root129_rup_cert (-744926192112 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082E2.g.lo = N3.frac (-744926192761) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-744926192761 : Int) * 1099511627776 = (-744926192761 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.lo))) = q11EdgeS000G035082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082E2.g.hi = N3.frac (-46557887007) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-744926192112 : Int) * 68719476736 = (-46557887007 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082E2AtanValue.hi))) = q11EdgeS000G035082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082E2.l.lo = N3.frac (-1964521725223) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1964521725223 : Int) * 2199023255552 = (-1964521725223 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.lo) = q11EdgeS000G035082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082E2.l.hi = N3.frac (-491130430505) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-491130430505 : Int) * 549755813888 = (-491130430505 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082E2LogValue.hi) = q11EdgeS000G035082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082E2.a.lo = N3.frac (779514910505) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (779514910505 : Int) * 549755813888 = (779514910505 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082E2AtanValue.lo = q11EdgeS000G035082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082E2.a.hi = N3.frac (389757455253) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (389757455253 : Int) * 274877906944 = (389757455253 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G035082E2AtanValue.hi = q11EdgeS000G035082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082E2_exact : edge (q11EdgeS000G035082X - 2) q11EdgeS000G035082Y = q11EdgeS000G035082E2 := by
  rw [q11EdgeS000G035082E2U_exact]
  exact q11EdgeS000G035082E2AtU_exact

end Li2Lean.P0.Q11Data
end
