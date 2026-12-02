/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082E2U : Rat := ((1847129121966420603601 : Rat) / 5085978456903348245000)
def q11EdgeS003G018082E2LogArgument : Rat := ((5666284122450682580048077912506521174167201 : Rat) / 25867176864084963361486857491744580025000000)
def q11EdgeS003G018082E2AtanArgument : Rat := ((1847129121966420603601 : Rat) / 1501465327350000000000)
theorem q11EdgeS003G018082E2U_exact : q11EdgeS003G018082X - 2 = q11EdgeS003G018082E2U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 1 - (2 : Int) * 5085978456903348245000) * (5085978456903348245000 : Int) = (1847129121966420603601 : Int) * 5085978456903348245000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082X - (2 : Rat)) = N3.frac (1847129121966420603601) (5085978456903348245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082E2U = N3.frac (1847129121966420603601) (5085978456903348245000) := rfl
  have hInt9 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1847129121966420603601 : Int) * 5085978456903348245000 = (1847129121966420603601 : Int) * 5085978456903348245000 := rfl
  have hBridge12 : (q11EdgeS003G018082X - (2 : Rat)) = q11EdgeS003G018082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082E2LogArgument_exact : q11EdgeS003G018082E2U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082E2LogArgument := by
  have hBridge1 : q11EdgeS003G018082E2U = N3.frac (1847129121966420603601) (5085978456903348245000) := rfl
  have hInt2 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847129121966420603601 : Int) * (1847129121966420603601 : Int) * (25867176864084963361486857491744580025000000 : Int) = (3411885993216439922025577912506521174167201 : Int) * 5085978456903348245000 * 5085978456903348245000 := rfl
  have hBridge6 : (q11EdgeS003G018082E2U * q11EdgeS003G018082E2U) = N3.frac (3411885993216439922025577912506521174167201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2U ^ 2) = (q11EdgeS003G018082E2U * q11EdgeS003G018082E2U) := pow_two q11EdgeS003G018082E2U
  have hBridge8 : (q11EdgeS003G018082E2U ^ 2) = N3.frac (3411885993216439922025577912506521174167201) (25867176864084963361486857491744580025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3411885993216439922025577912506521174167201 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 25867176864084963361486857491744580025000000) * (25867176864084963361486857491744580025000000 : Int) = (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082E2U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082E2LogArgument = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := rfl
  have hInt23 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 = (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 := rfl
  have hBridge26 : ((q11EdgeS003G018082E2U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082E2AtanArgument_exact : q11EdgeS003G018082E2U / q11EdgeS003G018082Y = q11EdgeS003G018082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G018082E2U = N3.frac (1847129121966420603601) (5085978456903348245000) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1847129121966420603601 : Int) * 1017195691380669649 * (1501465327350000000000 : Int) = (1847129121966420603601 : Int) * 5085978456903348245000 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082E2U / q11EdgeS003G018082Y) = N3.frac (1847129121966420603601) (1501465327350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082E2AtanArgument = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hInt10 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1847129121966420603601 : Int) * 1501465327350000000000 = (1847129121966420603601 : Int) * 1501465327350000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082E2U / q11EdgeS003G018082Y) = q11EdgeS003G018082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082E2LogK : Int := -2
def q11EdgeS003G018082E2LogDown : Rat := ((481702762667 : Rat) / 549755813888)
def q11EdgeS003G018082E2LogUp : Rat := ((963405525335 : Rat) / 1099511627776)
def q11EdgeS003G018082E2LogY : Rat := ((-68053051221 : Rat) / 1031458576555)
theorem q11EdgeS003G018082E2LogK_exact : logRed q11EdgeS003G018082E2LogArgument = q11EdgeS003G018082E2LogK := by
  have hBridge1 : q11EdgeS003G018082E2LogArgument = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := rfl
  have hInt2 : (25867176864084963361486857491744580025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6778526099780296246456458518030857016327199 : Int) * 5666284122450682580048077912506521174167201 + (1484856852165082312858844385738399925889542 : Int) * 25867176864084963361486857491744580025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082E2LogArgument.num = (5666284122450682580048077912506521174167201 : Int) ∧ q11EdgeS003G018082E2LogArgument.den = (25867176864084963361486857491744580025000000 : Nat) := N3.canonical hInt2 (-6778526099780296246456458518030857016327199) (1484856852165082312858844385738399925889542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5666284122450682580048077912506521174167201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5666284122450682580048077912506521174167201 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5666284122450682580048077912506521174167201 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25867176864084963361486857491744580025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25867176864084963361486857491744580025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25867176864084963361486857491744580025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5666284122450682580048077912506521174167201 : Int) * 4 * (6466794216021240840371714372936145006250000 : Int) = (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G018082E2LogArgument / pow2z (-2 : Int)) = N3.frac (5666284122450682580048077912506521174167201) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (6466794216021240840371714372936145006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6466794216021240840371714372936145006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (5666284122450682580048077912506521174167201 : Int) * 3 ≤ (4 : Int) * 6466794216021240840371714372936145006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8868324496732915621342623754225016502498397 rfl
  have hBridge43 : (q11EdgeS003G018082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (6466794216021240840371714372936145006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6466794216021240840371714372936145006249999 rfl
  have hInt46 : (2 : Int) * 6466794216021240840371714372936145006250000 ≤ (5666284122450682580048077912506521174167201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4065263935309566059400804991647273510001603 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (142 : Int) - 144 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G018082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5666284122450682580048077912506521174167201 : Int) - (Nat.log2 25867176864084963361486857491744580025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G018082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G018082E2LogDown_exact : rdn (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK) = q11EdgeS003G018082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G018082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G018082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G018082E2LogArgument = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := rfl
  have hInt11 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5666284122450682580048077912506521174167201 : Int) * 4 * (6466794216021240840371714372936145006250000 : Int) = (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK) = N3.frac (5666284122450682580048077912506521174167201) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6466794216021240840371714372936145006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (963405525334 : Int) * 6466794216021240840371714372936145006250000 ≤ (5666284122450682580048077912506521174167201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4237498750102444627372032640508009362274976 rfl
  have hInt19 : (5666284122450682580048077912506521174167201 : Int) * 1099511627776 < ((963405525334 : Int)+1) * 6466794216021240840371714372936145006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2229295465918796212999681732428135643975023 rfl
  have hBridge20 : (rdn (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK)) = N3.frac (963405525334) 1099511627776 := root129_rdn_cert (963405525334 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G018082E2LogDown = N3.frac (481702762667) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963405525334 : Int) * 549755813888 = (481702762667 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK)) = q11EdgeS003G018082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G018082E2LogUp_exact : rup (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK) = q11EdgeS003G018082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS003G018082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G018082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G018082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G018082E2LogArgument = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := rfl
  have hInt18 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5666284122450682580048077912506521174167201 : Int) * 4 * (6466794216021240840371714372936145006250000 : Int) = (5666284122450682580048077912506521174167201 : Int) * 25867176864084963361486857491744580025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK) = N3.frac (5666284122450682580048077912506521174167201) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6466794216021240840371714372936145006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((963405525335 : Int)-1) * 6466794216021240840371714372936145006250000 < (5666284122450682580048077912506521174167201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4237498750102444627372032640508009362274975 rfl
  have hInt26 : (5666284122450682580048077912506521174167201 : Int) * 1099511627776 ≤ (963405525335 : Int) * 6466794216021240840371714372936145006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229295465918796212999681732428135643975024 rfl
  have hBridge27 : (rup (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK)) = N3.frac (963405525335) 1099511627776 := root129_rup_cert (963405525335 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G018082E2LogUp = N3.frac (963405525335) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (963405525335 : Int) * 1099511627776 = (963405525335 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G018082E2LogArgument / pow2z q11EdgeS003G018082E2LogK)) = q11EdgeS003G018082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G018082E2LogY_exact : logCoordinate q11EdgeS003G018082E2LogDown = q11EdgeS003G018082E2LogY := by
  have hBridge1 : q11EdgeS003G018082E2LogDown = N3.frac (481702762667) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481702762667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68053051221 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082E2LogDown - (1 : Rat)) = N3.frac (-68053051221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((481702762667 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1031458576555 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082E2LogDown + (1 : Rat)) = N3.frac (1031458576555) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68053051221 : Int) * 549755813888 * (1031458576555 : Int) = (-68053051221 : Int) * 549755813888 * (1031458576555 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082E2LogDown - (1 : Rat)) / (q11EdgeS003G018082E2LogDown + (1 : Rat))) = N3.frac (-68053051221) (1031458576555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082E2LogDown = ((q11EdgeS003G018082E2LogDown - (1 : Rat)) / (q11EdgeS003G018082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082E2LogDown = N3.frac (-68053051221) (1031458576555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt23 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68053051221 : Int) * 1031458576555 = (-68053051221 : Int) * 1031458576555 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082E2LogDown = q11EdgeS003G018082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082E2LogH0 : Rat := ((105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732 : Rat) / 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125)
def q11EdgeS003G018082E2LogH1 : Rat := ((98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781 : Rat) / 295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375)
def q11EdgeS003G018082E2LogH2 : Rat := ((18603056400716829229102140690381329055499343484165783865640994615301807072 : Rat) / 92725988833255420164033806088377312885844012562341195311697196232168703125)
def q11EdgeS003G018082E2LogH3 : Rat := ((12493179290663352319023954212555603242787967356167 : Rat) / 87156120494822826827714029566040594031762569848125)
def q11EdgeS003G018082E2LogH4 : Rat := ((11744655706661927198665844 : Rat) / 105326772719737812771134475)
def q11EdgeS003G018082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082E2LogP1 : Rat := ((4631217780488049590841 : Rat) / 1063906795148866795668025)
def q11EdgeS003G018082E2LogP2 : Rat := ((21448178130308656285487321109080067511087281 : Rat) / 1131897668763932815944338046312215506906007400625)
def q11EdgeS003G018082E2LogP3 : Rat := ((99331183916160380438039661566113518054527472177750984723089193321 : Rat) / 1204233621211109352779659819329575492023948215095340198853210340677515625)
def q11EdgeS003G018082E2LogP4 : Rat := ((460024345109450526884247662710687727491950454405126879986024427951760969865862799972961 : Rat) / 1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625)
def q11EdgeS003G018082E2LogP5 : Rat := ((2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201 : Rat) / 1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625)
def q11EdgeS003G018082E2LogP6 : Rat := ((9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041 : Rat) / 1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625)
theorem q11EdgeS003G018082E2LogH6_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 6 0 = q11EdgeS003G018082E2LogH6 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082E2LogH5_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 5 1 = q11EdgeS003G018082E2LogH5 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1063906795148866795668025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH6)) = q11EdgeS003G018082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 5 0 q11EdgeS003G018082E2LogH6 q11EdgeS003G018082E2LogH5 q11EdgeS003G018082E2LogH6_exact hBridge32
theorem q11EdgeS003G018082E2LogH4_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 4 2 = q11EdgeS003G018082E2LogH4 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH4 = N3.frac (11744655706661927198665844) (105326772719737812771134475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11702974746637534752348275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (1 : Int) * (11702974746637534752348275 : Int) = (4631217780488049590841 : Int) * 1063906795148866795668025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH5) = N3.frac (4631217780488049590841) (11702974746637534752348275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11702974746637534752348275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (105326772719737812771134475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11702974746637534752348275 + (4631217780488049590841 : Int) * 9) * (105326772719737812771134475 : Int) = (11744655706661927198665844 : Int) * 9 * 11702974746637534752348275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH5)) = N3.frac (11744655706661927198665844) (105326772719737812771134475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (105326772719737812771134475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (105326772719737812771134475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11744655706661927198665844 : Int) * 105326772719737812771134475 = (11744655706661927198665844 : Int) * 105326772719737812771134475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH5)) = q11EdgeS003G018082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 4 1 q11EdgeS003G018082E2LogH5 q11EdgeS003G018082E2LogH4 q11EdgeS003G018082E2LogH5_exact hBridge32
theorem q11EdgeS003G018082E2LogH3_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 3 3 = q11EdgeS003G018082E2LogH3 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH3 = N3.frac (12493179290663352319023954212555603242787967356167) (87156120494822826827714029566040594031762569848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH4 = N3.frac (11744655706661927198665844) (105326772719737812771134475) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105326772719737812771134475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12450874356403260975387718509434370575966081406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (11744655706661927198665844 : Int) * (12450874356403260975387718509434370575966081406875 : Int) = (6043562037155906233747957588747523831697992756 : Int) * 1063906795148866795668025 * 105326772719737812771134475 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH4) = N3.frac (6043562037155906233747957588747523831697992756) (12450874356403260975387718509434370575966081406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12450874356403260975387718509434370575966081406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87156120494822826827714029566040594031762569848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12450874356403260975387718509434370575966081406875 + (6043562037155906233747957588747523831697992756 : Int) * 7) * (87156120494822826827714029566040594031762569848125 : Int) = (12493179290663352319023954212555603242787967356167 : Int) * 7 * 12450874356403260975387718509434370575966081406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH4)) = N3.frac (12493179290663352319023954212555603242787967356167) (87156120494822826827714029566040594031762569848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87156120494822826827714029566040594031762569848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87156120494822826827714029566040594031762569848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12493179290663352319023954212555603242787967356167 : Int) * 87156120494822826827714029566040594031762569848125 = (12493179290663352319023954212555603242787967356167 : Int) * 87156120494822826827714029566040594031762569848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH4)) = q11EdgeS003G018082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 3 2 q11EdgeS003G018082E2LogH4 q11EdgeS003G018082E2LogH3 q11EdgeS003G018082E2LogH4_exact hBridge32
theorem q11EdgeS003G018082E2LogH2_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 2 4 = q11EdgeS003G018082E2LogH2 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH2 = N3.frac (18603056400716829229102140690381329055499343484165783865640994615301807072) (92725988833255420164033806088377312885844012562341195311697196232168703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH3 = N3.frac (12493179290663352319023954212555603242787967356167) (87156120494822826827714029566040594031762569848125) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87156120494822826827714029566040594031762569848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (12493179290663352319023954212555603242787967356167 : Int) * (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) = (57858634065745196295379472705866478330540971697544803301555368868066447 : Int) * 1063906795148866795668025 * 87156120494822826827714029566040594031762569848125 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH3) = N3.frac (57858634065745196295379472705866478330540971697544803301555368868066447) (92725988833255420164033806088377312885844012562341195311697196232168703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92725988833255420164033806088377312885844012562341195311697196232168703125 + (57858634065745196295379472705866478330540971697544803301555368868066447 : Int) * 5) * (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) = (18603056400716829229102140690381329055499343484165783865640994615301807072 : Int) * 5 * 92725988833255420164033806088377312885844012562341195311697196232168703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH3)) = N3.frac (18603056400716829229102140690381329055499343484165783865640994615301807072) (92725988833255420164033806088377312885844012562341195311697196232168703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18603056400716829229102140690381329055499343484165783865640994615301807072 : Int) * 92725988833255420164033806088377312885844012562341195311697196232168703125 = (18603056400716829229102140690381329055499343484165783865640994615301807072 : Int) * 92725988833255420164033806088377312885844012562341195311697196232168703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH3)) = q11EdgeS003G018082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 2 3 q11EdgeS003G018082E2LogH3 q11EdgeS003G018082E2LogH2 q11EdgeS003G018082E2LogH3_exact hBridge32
theorem q11EdgeS003G018082E2LogH1_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 1 5 = q11EdgeS003G018082E2LogH1 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH1 = N3.frac (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781) (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH2 = N3.frac (18603056400716829229102140690381329055499343484165783865640994615301807072) (92725988833255420164033806088377312885844012562341195311697196232168703125) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92725988833255420164033806088377312885844012562341195311697196232168703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (18603056400716829229102140690381329055499343484165783865640994615301807072 : Int) * (98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125 : Int) = (86154805574421798335803422045721655315596991231997966274584935537108115718170471299217520227552 : Int) * 1063906795148866795668025 * 92725988833255420164033806088377312885844012562341195311697196232168703125 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH2) = N3.frac (86154805574421798335803422045721655315596991231997966274584935537108115718170471299217520227552) (98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125 + (86154805574421798335803422045721655315596991231997966274584935537108115718170471299217520227552 : Int) * 3) * (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 : Int) = (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781 : Int) * 3 * 98651809606598384315851383413670532742197404907356212261198207988332045452690784621519732280078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH2)) = N3.frac (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781) (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781 : Int) * 295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 = (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781 : Int) * 295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH2)) = q11EdgeS003G018082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 1 4 q11EdgeS003G018082E2LogH2 q11EdgeS003G018082E2LogH1 q11EdgeS003G018082E2LogH2_exact hBridge32
theorem q11EdgeS003G018082E2LogH0_exact : hsum (q11EdgeS003G018082E2LogY ^ 2) 0 6 = q11EdgeS003G018082E2LogH0 := by
  have hBridge1 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt2 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge6 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge8 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082E2LogH0 = N3.frac (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732) (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082E2LogH1 = N3.frac (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781) (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375) := rfl
  have hInt19 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4631217780488049590841 : Int) * (98910274023321649710858793679807697708144195881052206160021962794943369799845296035417384840760781 : Int) * (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) = (152691673243250825855638142130799598938993211466051243503231908669133109007934804221056251730272590603359238368736535607 : Int) * 1063906795148866795668025 * 295955428819795152947554150241011598226592214722068636783594623964996136358072353864559196840234375 := rfl
  have hBridge23 : ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH1) = N3.frac (152691673243250825855638142130799598938993211466051243503231908669133109007934804221056251730272590603359238368736535607) (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 + (152691673243250825855638142130799598938993211466051243503231908669133109007934804221056251730272590603359238368736535607 : Int) * 1) * (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) = (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732 : Int) * 1 * 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH1)) = N3.frac (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732) (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732 : Int) * 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 = (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732 : Int) * 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082E2LogY ^ 2) * q11EdgeS003G018082E2LogH1)) = q11EdgeS003G018082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 0 5 q11EdgeS003G018082E2LogH1 q11EdgeS003G018082E2LogH0 q11EdgeS003G018082E2LogH1_exact hBridge32
theorem q11EdgeS003G018082E2LogP0_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082E2LogP0 := by
  have hBridge1 : q11EdgeS003G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082E2LogP1_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082E2LogP1 := by
  have hBridge1 : q11EdgeS003G018082E2LogP1 = N3.frac (4631217780488049590841) (1063906795148866795668025) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4631217780488049590841 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP0 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4631217780488049590841 : Int) * 1063906795148866795668025 = (4631217780488049590841 : Int) * 1063906795148866795668025 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP0 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 0 q11EdgeS003G018082E2LogP0 q11EdgeS003G018082E2LogP1 q11EdgeS003G018082E2LogP0_exact hBridge19
theorem q11EdgeS003G018082E2LogP2_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082E2LogP2 := by
  have hBridge1 : q11EdgeS003G018082E2LogP2 = N3.frac (21448178130308656285487321109080067511087281) (1131897668763932815944338046312215506906007400625) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP1 = N3.frac (4631217780488049590841) (1063906795148866795668025) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1131897668763932815944338046312215506906007400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4631217780488049590841 : Int) * (4631217780488049590841 : Int) * (1131897668763932815944338046312215506906007400625 : Int) = (21448178130308656285487321109080067511087281 : Int) * 1063906795148866795668025 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP1 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (21448178130308656285487321109080067511087281) (1131897668763932815944338046312215506906007400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1131897668763932815944338046312215506906007400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1131897668763932815944338046312215506906007400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21448178130308656285487321109080067511087281 : Int) * 1131897668763932815944338046312215506906007400625 = (21448178130308656285487321109080067511087281 : Int) * 1131897668763932815944338046312215506906007400625 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP1 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 1 q11EdgeS003G018082E2LogP1 q11EdgeS003G018082E2LogP2 q11EdgeS003G018082E2LogP1_exact hBridge19
theorem q11EdgeS003G018082E2LogP3_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082E2LogP3 := by
  have hBridge1 : q11EdgeS003G018082E2LogP3 = N3.frac (99331183916160380438039661566113518054527472177750984723089193321) (1204233621211109352779659819329575492023948215095340198853210340677515625) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP2 = N3.frac (21448178130308656285487321109080067511087281) (1131897668763932815944338046312215506906007400625) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1131897668763932815944338046312215506906007400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1204233621211109352779659819329575492023948215095340198853210340677515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21448178130308656285487321109080067511087281 : Int) * (4631217780488049590841 : Int) * (1204233621211109352779659819329575492023948215095340198853210340677515625 : Int) = (99331183916160380438039661566113518054527472177750984723089193321 : Int) * 1131897668763932815944338046312215506906007400625 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP2 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (99331183916160380438039661566113518054527472177750984723089193321) (1204233621211109352779659819329575492023948215095340198853210340677515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1204233621211109352779659819329575492023948215095340198853210340677515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1204233621211109352779659819329575492023948215095340198853210340677515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99331183916160380438039661566113518054527472177750984723089193321 : Int) * 1204233621211109352779659819329575492023948215095340198853210340677515625 = (99331183916160380438039661566113518054527472177750984723089193321 : Int) * 1204233621211109352779659819329575492023948215095340198853210340677515625 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP2 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 2 q11EdgeS003G018082E2LogP2 q11EdgeS003G018082E2LogP3 q11EdgeS003G018082E2LogP2_exact hBridge19
theorem q11EdgeS003G018082E2LogP4_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082E2LogP4 := by
  have hBridge1 : q11EdgeS003G018082E2LogP4 = N3.frac (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961) (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP3 = N3.frac (99331183916160380438039661566113518054527472177750984723089193321) (1204233621211109352779659819329575492023948215095340198853210340677515625) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1204233621211109352779659819329575492023948215095340198853210340677515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99331183916160380438039661566113518054527472177750984723089193321 : Int) * (4631217780488049590841 : Int) * (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 : Int) = (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961 : Int) * 1204233621211109352779659819329575492023948215095340198853210340677515625 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP3 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961) (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961 : Int) * 1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 = (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961 : Int) * 1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP3 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 3 q11EdgeS003G018082E2LogP3 q11EdgeS003G018082E2LogP4 q11EdgeS003G018082E2LogP3_exact hBridge19
theorem q11EdgeS003G018082E2LogP5_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082E2LogP5 := by
  have hBridge1 : q11EdgeS003G018082E2LogP5 = N3.frac (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201) (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP4 = N3.frac (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961) (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (460024345109450526884247662710687727491950454405126879986024427951760969865862799972961 : Int) * (4631217780488049590841 : Int) * (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 : Int) = (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201 : Int) * 1281192332553225770335732252125591334314252011783846912483093610238078512372607592487269250390625 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP4 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201) (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201 : Int) * 1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 = (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201 : Int) * 1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP4 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 4 q11EdgeS003G018082E2LogP4 q11EdgeS003G018082E2LogP5 q11EdgeS003G018082E2LogP4_exact hBridge19
theorem q11EdgeS003G018082E2LogP6_exact : (q11EdgeS003G018082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082E2LogP6 := by
  have hBridge1 : q11EdgeS003G018082E2LogP6 = N3.frac (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041) (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625) := rfl
  have hBridge2 : q11EdgeS003G018082E2LogP5 = N3.frac (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201) (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625) := rfl
  have hBridge3 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hInt4 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge8 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge10 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge9.trans hBridge8
  have hInt11 : (1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2130472926528258019544262086477368941942577469680269456140668682074394519812916039303828172626826241913250201 : Int) * (4631217780488049590841 : Int) * (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 : Int) = (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041 : Int) * 1363069228496003593410936369632224993550645637824589172352375337357281268209349333590367042799099380375887882789072265625 * 1063906795148866795668025 := rfl
  have hBridge15 : (q11EdgeS003G018082E2LogP5 * (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041) (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041 : Int) * 1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 = (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041 : Int) * 1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 := rfl
  have hBridge19 : (q11EdgeS003G018082E2LogP5 * (q11EdgeS003G018082E2LogY ^ 2)) = q11EdgeS003G018082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2LogY ^ 2) 5 q11EdgeS003G018082E2LogP5 q11EdgeS003G018082E2LogP6 q11EdgeS003G018082E2LogP5_exact hBridge19
def q11EdgeS003G018082E2LogPositive : QI := ⟨((-417385971075 : Rat) / 274877906944), ((-834771942149 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082E2LogPositive_exact : logPos q11EdgeS003G018082E2LogArgument q11EdgeS003G018082E2LogK = q11EdgeS003G018082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082E2LogArgument q11EdgeS003G018082E2LogK q11EdgeS003G018082E2LogDown q11EdgeS003G018082E2LogUp q11EdgeS003G018082E2LogY q11EdgeS003G018082E2LogH0 q11EdgeS003G018082E2LogP6 q11EdgeS003G018082E2LogPositive
    q11EdgeS003G018082E2LogDown_exact q11EdgeS003G018082E2LogUp_exact q11EdgeS003G018082E2LogY_exact q11EdgeS003G018082E2LogH0_exact q11EdgeS003G018082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2LogDown = N3.frac (481702762667) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G018082E2LogUp = N3.frac (963405525335) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G018082E2LogY = N3.frac (-68053051221) (1031458576555) := rfl
  have hBridge7 : q11EdgeS003G018082E2LogH0 = N3.frac (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732) (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125) := rfl
  have hBridge8 : q11EdgeS003G018082E2LogP6 = N3.frac (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041) (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (481702762667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481702762666 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1031458576555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031458576554 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68053051221 : Int) * 1 < (0 : Int) * 1031458576555 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68053051220 rfl
  have hBridge16 : q11EdgeS003G018082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G018082E2LogY) = N3.frac (68053051221) (1031458576555) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68053051221) (1031458576555))
  have hInt18 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68053051221 : Int) * (105109022267435527518497738603812124102338707323959417514636132885179790761127833490679318547260924879546726213127300988732 : Int) * (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) = (-7152989676155019514531481630177895507397264695408338080648857268412502812461095028269958891182123030079626614244815576779662739841772 : Int) * 1031458576555 * 104956330594192276692642100461681324503399714112493366271132900976510657652119898686458262295530652288943366974758564453125 := rfl
  have hBridge22 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0) = N3.frac (-7152989676155019514531481630177895507397264695408338080648857268412502812461095028269958891182123030079626614244815576779662739841772) (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7152989676155019514531481630177895507397264695408338080648857268412502812461095028269958891182123030079626614244815576779662739841772 : Int) * (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) = (-14305979352310039029062963260355791014794529390816676161297714536825005624922190056539917782364246060159253228489631153559325479683544 : Int) * 1 * 108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) = N3.frac (-14305979352310039029062963260355791014794529390816676161297714536825005624922190056539917782364246060159253228489631153559325479683544) (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1495799169416485020070586169555172847504365872686907430939512861953638672523841775736160704433843963280529726205657321704915367530610311294054285682373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68053051221 : Int) * (9866684098186078652630918252936942704138801387731950838263995572672186128118689991388574195983586610654716812005937225614511009041 : Int) * (1495799169416485020070586169555172847504365872686907430939512861953638672523841775736160704433843963280529726205657321704915367530610311294054285682373046875 : Int) = (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 1031458576555 * 1450178614455221601694199477589967837391788502551036826149465670292400792944262005585472286900552023769031470066370223110229773982152422119140625 := rfl
  have hBridge32 : ((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) = N3.frac (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061) (1495799169416485020070586169555172847504365872686907430939512861953638672523841775736160704433843963280529726205657321704915367530610311294054285682373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1031458576555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68053051221 : Int) * (-68053051221 : Int) * (1063906795148866795668025 : Int) = (4631217780488049590841 : Int) * 1031458576555 * 1031458576555 := rfl
  have hBridge37 : (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) = N3.frac (4631217780488049590841) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G018082E2LogY ^ 2) = (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogY) := pow_two q11EdgeS003G018082E2LogY
  have hBridge39 : (q11EdgeS003G018082E2LogY ^ 2) = N3.frac (4631217780488049590841) (1063906795148866795668025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1063906795148866795668025 - (4631217780488049590841 : Int) * 1) * (1063906795148866795668025 : Int) = (1059275577368378746077184 : Int) * 1 * 1063906795148866795668025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2)) = N3.frac (1059275577368378746077184) (1063906795148866795668025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1495799169416485020070586169555172847504365872686907430939512861953638672523841775736160704433843963280529726205657321704915367530610311294054285682373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1063906795148866795668025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1489287911342913291733717714735769400224454065302343791412850381598070154061374680966079804937846277950032299832635095521053503723089683523882188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1059275577368378746077184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 1063906795148866795668025 * (1489287911342913291733717714735769400224454065302343791412850381598070154061374680966079804937846277950032299832635095521053503723089683523882188800000000000 : Int) = (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 1495799169416485020070586169555172847504365872686907430939512861953638672523841775736160704433843963280529726205657321704915367530610311294054285682373046875 * (1059275577368378746077184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))) = N3.frac (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061) (1489287911342913291733717714735769400224454065302343791412850381598070154061374680966079804937846277950032299832635095521053503723089683523882188800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1489287911342913291733717714735769400224454065302343791412850381598070154061374680966079804937846277950032299832635095521053503723089683523882188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * (744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 : Int) = (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 1 * 1489287911342913291733717714735769400224454065302343791412850381598070154061374680966079804937846277950032299832635095521053503723089683523882188800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2)))) = N3.frac (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061) (744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G018082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G018082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G018082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G018082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((963405525335 : Int) * 549755813888 - (481702762667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (963405525334 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (481702762667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (963405525334 : Int) = (1 : Int) * 1099511627776 * (481702762667 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) / q11EdgeS003G018082E2LogDown) = N3.frac (1) (963405525334) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14305979352310039029062963260355791014794529390816676161297714536825005624922190056539917782364246060159253228489631153559325479683544 : Int) * 744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 - (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375) * (1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000 : Int) = (-216485350546263214501983254595047531518416437568884028527588596188391051164482734713481035698022165886137775381354814260050954500023000106218883717957862507 : Int) * 108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 * 744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) = N3.frac (-216485350546263214501983254595047531518416437568884028527588596188391051164482734713481035698022165886137775381354814260050954500023000106218883717957862507) (1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G018082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-216485350546263214501983254595047531518416437568884028527588596188391051164482734713481035698022165886137775381354814260050954500023000106218883717957862507 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000) * (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Int) = (-121461715209122730749808958517255926301755290218921780916346295004012900636799546620664678920602732300129865662514546676033802700358695865240458835423786458370566751 : Int) * 1638216702477204620907089486209346340246899471832578170554135419757877169467512149062687785431630905745035529815898605073158854095398651876270407680000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogK : Rat) * L2.hi)) = N3.frac (-121461715209122730749808958517255926301755290218921780916346295004012900636799546620664678920602732300129865662514546676033802700358695865240458835423786458370566751) (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14305979352310039029062963260355791014794529390816676161297714536825005624922190056539917782364246060159253228489631153559325479683544 : Int) * 744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 + (671457958315283403736626546275381595527900099532868331414633577427177510418906878351386688673429912090175227552689873770854950899135567089061 : Int) * 108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375) * (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) = (-1082426752731301300434833336740355451808064129449318528835753257838664133883710275662175962538787098923538061448708087445248613322892041722174637607313353193 : Int) * 108258107355121563067367324184271127294303711376666352715902990228459452432642509077325053481766873348324177864793465505615534521484375 * 744643955671456645866858857367884700112227032651171895706425190799035077030687340483039902468923138975016149916317547760526751861544841761941094400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) = N3.frac (-1082426752731301300434833336740355451808064129449318528835753257838664133883710275662175962538787098923538061448708087445248613322892041722174637607313353193) (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963405525334 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1082426752731301300434833336740355451808064129449318528835753257838664133883710275662175962538787098923538061448708087445248613322892041722174637607313353193 : Int) * 963405525334 + (1 : Int) * 8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000) * (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) = (-1082426752722799082732120574747601273939438312410212930528019221314441887078867470328959647670736918537423507787867376856258898230025795777135380007313353193 : Int) * 8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 * 963405525334 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) / q11EdgeS003G018082E2LogDown)) = N3.frac (-1082426752722799082732120574747601273939438312410212930528019221314441887078867470328959647670736918537423507787867376856258898230025795777135380007313353193) (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G018082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1082426752722799082732120574747601273939438312410212930528019221314441887078867470328959647670736918537423507787867376856258898230025795777135380007313353193 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000) * (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Int) = (-121461715209039557021350190301900375228886981915246969632045584512354315183195175942578504091363972218255917938166665782464991864731272126913401929921540893324055969 : Int) * 8191083512386023104535447431046731701234497359162890852770677098789385847337560745313438927158154528725177649079493025365794270476993259381352038400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) / q11EdgeS003G018082E2LogDown)) + ((q11EdgeS003G018082E2LogK : Rat) * L2.lo)) = N3.frac (-121461715209039557021350190301900375228886981915246969632045584512354315183195175942578504091363972218255917938166665782464991864731272126913401929921540893324055969) (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1669543884300 : Int) * 79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 ≤ (-121461715209122730749808958517255926301755290218921780916346295004012900636799546620664678920602732300129865662514546676033802700358695865240458835423786458370566751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48703652062022190252732353766046606613327819356760229704185371613929426705525047330809133028665972299616504150329741568098235332746051570020060367552091000326324224 rfl
  have hInt115 : (-121461715209122730749808958517255926301755290218921780916346295004012900636799546620664678920602732300129865662514546676033802700358695865240458835423786458370566751 : Int) * 1099511627776 < ((-1669543884300 : Int)+1) * 79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31287397863622566627496625052769132656540318916314876279903271928935669459880819322642418994362880519965308828962182507739599339880835728625955632447908999673675775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogK : Rat) * L2.hi))) = N3.frac (-1669543884300) 1099511627776 := root129_rdn_cert (-1669543884300 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1669543884298 : Int)-1) * 79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 < (-121461715209039557021350190301900375228886981915246969632045584512354315183195175942578504091363972218255917938166665782464991864731272126913401929921540893324055969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60163083702276689537975853674167719600368758854772430276949290209201261110734159574985517578792414324904160555050429237595849453404581503529476415118050066281005055 rfl
  have hInt119 : (-121461715209039557021350190301900375228886981915246969632045584512354315183195175942578504091363972218255917938166665782464991864731272126913401929921540893324055969 : Int) * 1099511627776 ≤ (-1669543884298 : Int) * 79991049925644756880228978818815739269868138273075105984088643542865096165405866653451552023028852819581812979291924075837834672626887298646016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19827966223368067342253125144648019669499379418302675707139353333663835054671707078466034444236438494677652424241494838241985219222305795116539584881949933718994944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) / q11EdgeS003G018082E2LogDown)) + ((q11EdgeS003G018082E2LogK : Rat) * L2.lo))) = N3.frac (-1669543884298) 1099511627776 := root129_rup_cert (-1669543884298 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G018082E2LogPositive.lo = N3.frac (-417385971075) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G018082E2LogPositive.hi = N3.frac (-834771942149) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1669543884300 : Int) * 274877906944 = (-417385971075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogK : Rat) * L2.hi))) = q11EdgeS003G018082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1669543884298 : Int) * 549755813888 = (-834771942149 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G018082E2LogY * q11EdgeS003G018082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G018082E2LogY) * q11EdgeS003G018082E2LogP6) / ((1 : Rat) - (q11EdgeS003G018082E2LogY ^ 2))))) + ((q11EdgeS003G018082E2LogUp - q11EdgeS003G018082E2LogDown) / q11EdgeS003G018082E2LogDown)) + ((q11EdgeS003G018082E2LogK : Rat) * L2.lo))) = q11EdgeS003G018082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G018082E2LogValue : QI := ⟨((-417385971075 : Rat) / 274877906944), ((-834771942149 : Rat) / 549755813888)⟩
theorem q11EdgeS003G018082E2LogValue_exact : logI q11EdgeS003G018082E2LogArgument = q11EdgeS003G018082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082E2LogArgument q11EdgeS003G018082E2LogK q11EdgeS003G018082E2LogPositive q11EdgeS003G018082E2LogValue q11EdgeS003G018082E2LogK_exact q11EdgeS003G018082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2LogArgument = N3.frac (5666284122450682580048077912506521174167201) (25867176864084963361486857491744580025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt7 : (0 : Int) * 25867176864084963361486857491744580025000000 < (5666284122450682580048077912506521174167201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5666284122450682580048077912506521174167200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082E2LogPositive.lo = N3.frac (-417385971075) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G018082E2LogPositive.hi = N3.frac (-834771942149) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G018082E2LogValue.lo = N3.frac (-417385971075) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G018082E2LogValue.hi = N3.frac (-834771942149) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-417385971075 : Int) * 274877906944 = (-417385971075 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G018082E2LogPositive.lo = q11EdgeS003G018082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-834771942149 : Int) * 549755813888 = (-834771942149 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G018082E2LogPositive.hi = q11EdgeS003G018082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082E2AtanMagnitude : Rat := ((1847129121966420603601 : Rat) / 1501465327350000000000)
def q11EdgeS003G018082E2AtanReduced : Rat := ((1501465327350000000000 : Rat) / 1847129121966420603601)
def q11EdgeS003G018082E2AtanRatio : Rat := ((464473943500738189197 : Rat) / 11892912469915682414404)
def q11EdgeS003G018082E2AtanDown : Rat := ((42941079653 : Rat) / 1099511627776)
def q11EdgeS003G018082E2AtanUp : Rat := ((21470539827 : Rat) / 549755813888)
def q11EdgeS003G018082E2AtanIndex : Nat := 3
theorem q11EdgeS003G018082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082E2AtanArgument = q11EdgeS003G018082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082E2AtanArgument = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (0 : Int) * 1501465327350000000000 ≤ (1847129121966420603601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847129121966420603601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082E2AtanMagnitude = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847129121966420603601 : Int) * 1501465327350000000000 = (1847129121966420603601 : Int) * 1501465327350000000000 := rfl
  have hBridge11 : q11EdgeS003G018082E2AtanArgument = q11EdgeS003G018082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082E2AtanMagnitude = q11EdgeS003G018082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G018082E2AtanMagnitude = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt5 : (1 : Int) * 1501465327350000000000 < (1847129121966420603601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345663794616420603600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1501465327350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1501465327350000000000 * (1847129121966420603601 : Int) = (1501465327350000000000 : Int) * 1 * (1847129121966420603601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082E2AtanMagnitude) = N3.frac (1501465327350000000000) (1847129121966420603601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082E2AtanReduced = N3.frac (1501465327350000000000) (1847129121966420603601) := rfl
  have hInt14 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1501465327350000000000 : Int) * 1847129121966420603601 = (1501465327350000000000 : Int) * 1847129121966420603601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082E2AtanMagnitude) = q11EdgeS003G018082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082E2AtanIndex_exact : atIdx q11EdgeS003G018082E2AtanReduced = q11EdgeS003G018082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G018082E2AtanReduced = N3.frac (1501465327350000000000) (1847129121966420603601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1847129121966420603601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847129121966420603600 rfl
  have hInt12 : (1 : Int) * 1847129121966420603601 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10164593496833579396399 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1847129121966420603601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847129121966420603600 rfl
  have hInt24 : (3 : Int) * 1847129121966420603601 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6470335252900738189197 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (1847129121966420603601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847129121966420603600 rfl
  have hInt36 : (5 : Int) * 1847129121966420603601 ≤ (1501465327350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2776077008967896981995 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G018082E2AtanIndex]
theorem q11EdgeS003G018082E2AtanRatio_exact : (q11EdgeS003G018082E2AtanReduced - (q11EdgeS003G018082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082E2AtanReduced * ((q11EdgeS003G018082E2AtanIndex : Rat) / 4)) = q11EdgeS003G018082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G018082E2AtanReduced = N3.frac (1501465327350000000000) (1847129121966420603601) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G018082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G018082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G018082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7388516487865682414404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1501465327350000000000 : Int) * 4 - (3 : Int) * 1847129121966420603601) * (7388516487865682414404 : Int) = (464473943500738189197 : Int) * 1847129121966420603601 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082E2AtanReduced - ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (464473943500738189197) (7388516487865682414404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1501465327350000000000 : Int) * (3 : Int) * (1847129121966420603601 : Int) = (1126098995512500000000 : Int) * 1847129121966420603601 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082E2AtanReduced * ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (1126098995512500000000) (1847129121966420603601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1847129121966420603601 + (1126098995512500000000 : Int) * 1) * (1847129121966420603601 : Int) = (2973228117478920603601 : Int) * 1 * 1847129121966420603601 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082E2AtanReduced * ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2973228117478920603601) (1847129121966420603601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7388516487865682414404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1847129121966420603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11892912469915682414404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2973228117478920603601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (464473943500738189197 : Int) * 1847129121966420603601 * (11892912469915682414404 : Int) = (464473943500738189197 : Int) * 7388516487865682414404 * (2973228117478920603601 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082E2AtanReduced - ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082E2AtanReduced * ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (464473943500738189197) (11892912469915682414404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082E2AtanRatio = N3.frac (464473943500738189197) (11892912469915682414404) := rfl
  have hInt35 : (11892912469915682414404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (11892912469915682414404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (464473943500738189197 : Int) * 11892912469915682414404 = (464473943500738189197 : Int) * 11892912469915682414404 := rfl
  have hBridge38 : ((q11EdgeS003G018082E2AtanReduced - ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082E2AtanReduced * ((q11EdgeS003G018082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082E2AtanDown_exact : rdn q11EdgeS003G018082E2AtanRatio = q11EdgeS003G018082E2AtanDown := by
  have hBridge1 : q11EdgeS003G018082E2AtanRatio = N3.frac (464473943500738189197) (11892912469915682414404) := rfl
  have hInt2 : 0 < (11892912469915682414404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42941079653 : Int) * 11892912469915682414404 ≤ (464473943500738189197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228217510826609814060 rfl
  have hInt4 : (464473943500738189197 : Int) * 1099511627776 < ((42941079653 : Int)+1) * 11892912469915682414404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10664694959089072600343 rfl
  have hBridge5 : (rdn q11EdgeS003G018082E2AtanRatio) = N3.frac (42941079653) 1099511627776 := root129_rdn_cert (42941079653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42941079653 : Int) * 1099511627776 = (42941079653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082E2AtanRatio) = q11EdgeS003G018082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082E2AtanUp_exact : rup q11EdgeS003G018082E2AtanRatio = q11EdgeS003G018082E2AtanUp := by
  have hBridge1 : q11EdgeS003G018082E2AtanRatio = N3.frac (464473943500738189197) (11892912469915682414404) := rfl
  have hInt2 : 0 < (11892912469915682414404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42941079654 : Int)-1) * 11892912469915682414404 < (464473943500738189197 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228217510826609814059 rfl
  have hInt4 : (464473943500738189197 : Int) * 1099511627776 ≤ (42941079654 : Int) * 11892912469915682414404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10664694959089072600344 rfl
  have hBridge5 : (rup q11EdgeS003G018082E2AtanRatio) = N3.frac (42941079654) 1099511627776 := root129_rup_cert (42941079654 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082E2AtanUp = N3.frac (21470539827) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42941079654 : Int) * 549755813888 = (21470539827 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082E2AtanRatio) = q11EdgeS003G018082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082E2AtanH0 : Rat := ((8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G018082E2AtanH1 : Rat := ((2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G018082E2AtanH2 : Rat := ((1223092613050556637399012353359878857695219430121581752845173153082178221613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G018082E2AtanH3 : Rat := ((144517229270491127380262535136421524978888679892559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082E2AtanH4 : Rat := ((13281588588865033306364255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082E2AtanP1 : Rat := ((1843936321765290600409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082E2AtanP2 : Rat := ((3400101158725309310013774813652367710967281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082E2AtanP3 : Rat := ((6269570024249849355906076960173286733100742054243796450644217929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082E2AtanP4 : Rat := ((11560687889565191014298107074893957428174667410529869485249428320099595882728652532961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082E2AtanP5 : Rat := ((21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082E2AtanP6 : Rat := ((39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082E2AtanH6_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 6 0 = q11EdgeS003G018082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082E2AtanH5_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 5 1 = q11EdgeS003G018082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1843936321765290600409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH6)) = q11EdgeS003G018082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 5 0 q11EdgeS003G018082E2AtanH6 q11EdgeS003G018082E2AtanH5 q11EdgeS003G018082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_16a0da4ed969e783 : q11EdgeS003G018082E2AtanH4 = N3.frac (13281588588865033306364255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanH4_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 4 2 = q11EdgeS003G018082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH4 = N3.frac (13281588588865033306364255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16a0da4ed969e783
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1843936321765290600409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1843936321765290600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH5) = N3.frac (-1843936321765290600409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1843936321765290600409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281588588865033306364255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH5)) = N3.frac (13281588588865033306364255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281588588865033306364255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281588588865033306364255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH5)) = q11EdgeS003G018082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 4 1 q11EdgeS003G018082E2AtanH5 q11EdgeS003G018082E2AtanH4 q11EdgeS003G018082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c6d5e3c7533b40e9 : q11EdgeS003G018082E2AtanH3 = N3.frac (144517229270491127380262535136421524978888679892559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanH3_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 3 3 = q11EdgeS003G018082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH3 = N3.frac (144517229270491127380262535136421524978888679892559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6d5e3c7533b40e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH4 = N3.frac (13281588588865033306364255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16a0da4ed969e783
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1843936321765290600409 : Int) * (13281588588865033306364255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24490403609751645986037614641499138149805980295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH4) = N3.frac (-24490403609751645986037614641499138149805980295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24490403609751645986037614641499138149805980295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144517229270491127380262535136421524978888679892559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH4)) = N3.frac (144517229270491127380262535136421524978888679892559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144517229270491127380262535136421524978888679892559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144517229270491127380262535136421524978888679892559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH4)) = q11EdgeS003G018082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 3 2 q11EdgeS003G018082E2AtanH4 q11EdgeS003G018082E2AtanH3 q11EdgeS003G018082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_36c62782cd926708 : q11EdgeS003G018082E2AtanH2 = N3.frac (1223092613050556637399012353359878857695219430121581752845173153082178221613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanH2_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 2 4 = q11EdgeS003G018082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH2 = N3.frac (1223092613050556637399012353359878857695219430121581752845173153082178221613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36c62782cd926708
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH3 = N3.frac (144517229270491127380262535136421524978888679892559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c6d5e3c7533b40e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1843936321765290600409 : Int) * (144517229270491127380262535136421524978888679892559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-266480568172740600442562930992734754645382082644437026619988882721456631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH3) = N3.frac (-266480568172740600442562930992734754645382082644437026619988882721456631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-266480568172740600442562930992734754645382082644437026619988882721456631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223092613050556637399012353359878857695219430121581752845173153082178221613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH3)) = N3.frac (1223092613050556637399012353359878857695219430121581752845173153082178221613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223092613050556637399012353359878857695219430121581752845173153082178221613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223092613050556637399012353359878857695219430121581752845173153082178221613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH3)) = q11EdgeS003G018082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 2 3 q11EdgeS003G018082E2AtanH3 q11EdgeS003G018082E2AtanH2 q11EdgeS003G018082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20fc1f33baf92811 : q11EdgeS003G018082E2AtanH1 = N3.frac (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanH1_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 1 5 = q11EdgeS003G018082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH1 = N3.frac (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20fc1f33baf92811
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH2 = N3.frac (1223092613050556637399012353359878857695219430121581752845173153082178221613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36c62782cd926708
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1843936321765290600409 : Int) * (1223092613050556637399012353359878857695219430121581752845173153082178221613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2255304894086741273164939045994717277870595214723185587648807986005982726967225745908756630439717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH2) = N3.frac (-2255304894086741273164939045994717277870595214723185587648807986005982726967225745908756630439717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2255304894086741273164939045994717277870595214723185587648807986005982726967225745908756630439717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH2)) = N3.frac (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH2)) = q11EdgeS003G018082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 1 4 q11EdgeS003G018082E2AtanH2 q11EdgeS003G018082E2AtanH1 q11EdgeS003G018082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_056c19d6a9cf2886 : q11EdgeS003G018082E2AtanH0 = N3.frac (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanH0_exact : hsum (-q11EdgeS003G018082E2AtanDown ^ 2) 0 6 = q11EdgeS003G018082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge8 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (-1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082E2AtanH0 = N3.frac (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_056c19d6a9cf2886
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082E2AtanH1 = N3.frac (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20fc1f33baf92811
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1843936321765290600409 : Int) * (2464809721594564403893085131579837975088253128107210763701184249048657800549672609530612453781305563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4544952171888411052245217800391285650950408094032979930362901746609116531752296204610587386478347338834841819688161775267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH1) = N3.frac (-4544952171888411052245217800391285650950408094032979930362901746609116531752296204610587386478347338834841819688161775267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4544952171888411052245217800391285650950408094032979930362901746609116531752296204610587386478347338834841819688161775267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH1)) = N3.frac (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082E2AtanDown ^ 2)) * q11EdgeS003G018082E2AtanH1)) = q11EdgeS003G018082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082E2AtanDown ^ 2) 0 5 q11EdgeS003G018082E2AtanH1 q11EdgeS003G018082E2AtanH0 q11EdgeS003G018082E2AtanH1_exact hBridge33
theorem q11EdgeS003G018082E2AtanP0_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_92f345fe4943dbcc : q11EdgeS003G018082E2AtanP1 = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP1_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP1 = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92f345fe4943dbcc
  have hBridge2 : q11EdgeS003G018082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP0 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1843936321765290600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1843936321765290600409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP0 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 0 q11EdgeS003G018082E2AtanP0 q11EdgeS003G018082E2AtanP1 q11EdgeS003G018082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf3144fa131ff86f : q11EdgeS003G018082E2AtanP2 = N3.frac (3400101158725309310013774813652367710967281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP2_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP2 = N3.frac (3400101158725309310013774813652367710967281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf3144fa131ff86f
  have hBridge2 : q11EdgeS003G018082E2AtanP1 = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_92f345fe4943dbcc
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1843936321765290600409 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3400101158725309310013774813652367710967281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP1 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (3400101158725309310013774813652367710967281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3400101158725309310013774813652367710967281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3400101158725309310013774813652367710967281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP1 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 1 q11EdgeS003G018082E2AtanP1 q11EdgeS003G018082E2AtanP2 q11EdgeS003G018082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_474efb709dc91044 : q11EdgeS003G018082E2AtanP3 = N3.frac (6269570024249849355906076960173286733100742054243796450644217929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP3_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP3 = N3.frac (6269570024249849355906076960173286733100742054243796450644217929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_474efb709dc91044
  have hBridge2 : q11EdgeS003G018082E2AtanP2 = N3.frac (3400101158725309310013774813652367710967281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf3144fa131ff86f
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3400101158725309310013774813652367710967281 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6269570024249849355906076960173286733100742054243796450644217929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP2 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (6269570024249849355906076960173286733100742054243796450644217929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6269570024249849355906076960173286733100742054243796450644217929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6269570024249849355906076960173286733100742054243796450644217929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP2 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 2 q11EdgeS003G018082E2AtanP2 q11EdgeS003G018082E2AtanP3 q11EdgeS003G018082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d75c93fb692a3026 : q11EdgeS003G018082E2AtanP4 = N3.frac (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP4_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP4 = N3.frac (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d75c93fb692a3026
  have hBridge2 : q11EdgeS003G018082E2AtanP3 = N3.frac (6269570024249849355906076960173286733100742054243796450644217929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_474efb709dc91044
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6269570024249849355906076960173286733100742054243796450644217929 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP3 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP3 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 3 q11EdgeS003G018082E2AtanP3 q11EdgeS003G018082E2AtanP4 q11EdgeS003G018082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_82b0421ec7539cfa : q11EdgeS003G018082E2AtanP5 = N3.frac (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP5_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP5 = N3.frac (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82b0421ec7539cfa
  have hBridge2 : q11EdgeS003G018082E2AtanP4 = N3.frac (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d75c93fb692a3026
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11560687889565191014298107074893957428174667410529869485249428320099595882728652532961 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP4 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP4 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 4 q11EdgeS003G018082E2AtanP4 q11EdgeS003G018082E2AtanP5 q11EdgeS003G018082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ce55e7b16bffc877 : q11EdgeS003G018082E2AtanP6 = N3.frac (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanP6_exact : (q11EdgeS003G018082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G018082E2AtanP6 = N3.frac (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ce55e7b16bffc877
  have hBridge2 : q11EdgeS003G018082E2AtanP5 = N3.frac (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82b0421ec7539cfa
  have hBridge3 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42941079653 : Int) * (42941079653 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1843936321765290600409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082E2AtanDown ^ 2) = (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanDown) := pow_two q11EdgeS003G018082E2AtanDown
  have hBridge10 : (q11EdgeS003G018082E2AtanDown ^ 2) = N3.frac (1843936321765290600409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21317172304161378384713510074223005392296785380584920914769283731112601953798446968687112426658262352581049 : Int) * (1843936321765290600409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082E2AtanP5 * (q11EdgeS003G018082E2AtanDown ^ 2)) = N3.frac (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082E2AtanP5 * (q11EdgeS003G018082E2AtanDown ^ 2)) = q11EdgeS003G018082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082E2AtanDown ^ 2) 5 q11EdgeS003G018082E2AtanP5 q11EdgeS003G018082E2AtanP6 q11EdgeS003G018082E2AtanP5_exact hBridge19
def q11EdgeS003G018082E2AtanSeries : QI := ⟨((6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227 : Rat) / (45045 * 2 ^ 520)), ((6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G018082E2AtanShifted : QI := ⟨((10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082E2AtanPositive : QI := ⟨((13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Rat) / (4295825958251953125 * 2 ^ 520)), ((13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082E2AtanValue : QI := ⟨((976652607185 : Rat) / 1099511627776), ((976652607187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d6fc976bd07bf28 : q11EdgeS003G018082E2AtanSeries.lo = N3.frac (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1277b69fddd601f5 : q11EdgeS003G018082E2AtanSeries.hi = N3.frac (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanSeries_exact : atser q11EdgeS003G018082E2AtanRatio = q11EdgeS003G018082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082E2AtanRatio q11EdgeS003G018082E2AtanDown q11EdgeS003G018082E2AtanUp q11EdgeS003G018082E2AtanH0 q11EdgeS003G018082E2AtanP6 q11EdgeS003G018082E2AtanSeries
    q11EdgeS003G018082E2AtanDown_exact q11EdgeS003G018082E2AtanUp_exact q11EdgeS003G018082E2AtanH0_exact q11EdgeS003G018082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2AtanDown = N3.frac (42941079653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082E2AtanUp = N3.frac (21470539827) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082E2AtanH0 = N3.frac (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_056c19d6a9cf2886
  have hBridge7 : q11EdgeS003G018082E2AtanP6 = N3.frac (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ce55e7b16bffc877
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42941079653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42941079653 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G018082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42941079653 : Int) * (8942950875399249852105514713190044858901480164059226492027871768666734893756602443187110561729199238586569649065881902772573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (384019965873385266075711377059657166012731605804466752603736611114388252684236757907552121814131117920052838436570291831648258736757169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) = N3.frac (384019965873385266075711377059657166012731605804466752603736611114388252684236757907552121814131117920052838436570291831648258736757169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42941079653 : Int) * (39307508288972256640671319638525642208790890125633595367084075305428491145718559141763156246963924898128890920648120840045049041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) = N3.frac (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat)) = N3.frac (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((384019965873385266075711377059657166012731605804466752603736611114388252684236757907552121814131117920052838436570291831648258736757169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) - ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat))) = N3.frac (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((384019965873385266075711377059657166012731605804466752603736611114388252684236757907552121814131117920052838436570291831648258736757169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1687906844397715413914225335990552769570668469705603395750729052038255141583905878026843011261562438468062615684099459377143722977872262773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6035271475894234707099941573793463420279073032862682212240517774812955189223180180163441823318708799607496069232473200027380400681468407424032321893903665993117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) + ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat))) = N3.frac (6035271475894234707099941573793463420279073032862682212240517774812955189223180180163441823318708799607496069232473200027380400681468407424032321893903665993117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21470539827 : Int) * 1099511627776 - (42941079653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G018082E2AtanUp - q11EdgeS003G018082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6035271475894234707099941573793463420279073032862682212240517774812955189223180180163441823318708799607496069232473200027380400681468407424032321893903665993117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) + ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G018082E2AtanUp - q11EdgeS003G018082E2AtanDown)) = N3.frac (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G018082E2AtanSeries.lo = N3.frac (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d6fc976bd07bf28
  have hBridge52 : q11EdgeS003G018082E2AtanSeries.hi = N3.frac (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1277b69fddd601f5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) - ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat))) = q11EdgeS003G018082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanH0) + ((q11EdgeS003G018082E2AtanDown * q11EdgeS003G018082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G018082E2AtanUp - q11EdgeS003G018082E2AtanDown)) = q11EdgeS003G018082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5e4069024efeb477 : q11EdgeS003G018082E2AtanShifted.lo = N3.frac (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_143f376422d7f63f : q11EdgeS003G018082E2AtanShifted.hi = N3.frac (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanShifted_exact : atanS q11EdgeS003G018082E2AtanReduced = q11EdgeS003G018082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082E2AtanReduced q11EdgeS003G018082E2AtanRatio q11EdgeS003G018082E2AtanIndex q11EdgeS003G018082E2AtanSeries q11EdgeS003G018082E2AtanShifted
    q11EdgeS003G018082E2AtanIndex_exact q11EdgeS003G018082E2AtanRatio_exact q11EdgeS003G018082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082E2AtanSeries.lo = N3.frac (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d6fc976bd07bf28
  have hBridge9 : q11EdgeS003G018082E2AtanSeries.hi = N3.frac (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1277b69fddd601f5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6035271475894234695402747142117295601853491454448151519115785279753123656670627849538333692142241064881474001189845501443706473990659153940426321657248884976227 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G018082E2AtanSeries.lo) = N3.frac (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6035271476034853870548925443856047467495106209105127815576861400303405914469505050138578165677027988019991065073367604139744162009793861488505862705525506971037 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G018082E2AtanSeries.hi) = N3.frac (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082E2AtanShifted.lo = N3.frac (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4069024efeb477
  have hBridge21 : q11EdgeS003G018082E2AtanShifted.hi = N3.frac (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_143f376422d7f63f
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G018082E2AtanSeries.lo) = q11EdgeS003G018082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G018082E2AtanSeries.hi) = q11EdgeS003G018082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d69c3a93617a9653 : q11EdgeS003G018082E2AtanPositive.lo = N3.frac (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4de4e4a73b957aee : q11EdgeS003G018082E2AtanPositive.hi = N3.frac (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082E2AtanPositive_exact : atanP q11EdgeS003G018082E2AtanMagnitude = q11EdgeS003G018082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082E2AtanMagnitude q11EdgeS003G018082E2AtanReduced q11EdgeS003G018082E2AtanShifted q11EdgeS003G018082E2AtanPositive
    q11EdgeS003G018082E2AtanReduced_exact q11EdgeS003G018082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2AtanMagnitude = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (1 : Int) * 1501465327350000000000 < (1847129121966420603601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345663794616420603600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082E2AtanShifted.lo = N3.frac (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e4069024efeb477
  have hBridge24 : q11EdgeS003G018082E2AtanShifted.hi = N3.frac (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_143f376422d7f63f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10063984462735101242131136414606956550242262167295314968836599523842412267749893512771571465815085453081029024257554757818011774984491337139996308399360047738685742253308076301 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082E2AtanShifted.hi) = N3.frac (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10063984462721690752543277193430900306064701874535964480631926998713307667426982822095859751081688862698219631958825842325904970690625243011080462430827462584621687902246575859 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082E2AtanShifted.lo) = N3.frac (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082E2AtanPositive.lo = N3.frac (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d69c3a93617a9653
  have hBridge46 : q11EdgeS003G018082E2AtanPositive.hi = N3.frac (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4de4e4a73b957aee
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082E2AtanShifted.hi) = q11EdgeS003G018082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082E2AtanShifted.lo) = q11EdgeS003G018082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082E2AtanValue_exact : atanI q11EdgeS003G018082E2AtanArgument = q11EdgeS003G018082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082E2AtanArgument q11EdgeS003G018082E2AtanMagnitude q11EdgeS003G018082E2AtanPositive q11EdgeS003G018082E2AtanValue
    q11EdgeS003G018082E2AtanMagnitude_exact q11EdgeS003G018082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2AtanArgument = N3.frac (1847129121966420603601) (1501465327350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1501465327350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1501465327349999999999 rfl
  have hInt7 : (0 : Int) * 1501465327350000000000 ≤ (1847129121966420603601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847129121966420603601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082E2AtanPositive.lo = N3.frac (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d69c3a93617a9653
  have hBridge10 : q11EdgeS003G018082E2AtanPositive.hi = N3.frac (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4de4e4a73b957aee
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (976652607185 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3037897908330610480266325191343873269010796191983122934143499817149415846617636016425683957921011461972032642935836782952114058735944248933199817776774328143018649228970819584 rfl
  have hInt13 : (13097388515725395687841832213258441906687170646636611589051182802830204886434808139837034481884801898405647801740298336592217440475240758267107463579254896404799177478837935859 : Int) * 1099511627776 < ((976652607185 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11707090084937560573208087798016047112149067904417862410083986150439618839287220516046006172961023813914136425716757556908905073374996504075518534749569863856981350771029180415 rfl
  have hBridge14 : (rdn q11EdgeS003G018082E2AtanPositive.lo) = N3.frac (976652607185) 1099511627776 := root129_rdn_cert (976652607185 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((976652607187 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3037899232144059819288434739262475583553515159116116221206011399183223799157081826321909235618513162622557366896013879680049822814468624693727733889285703977612876039151681535 rfl
  have hInt17 : (13097388515738806177503416374400839006132103004342761679161654648441314413478856260350691370047722771450815644693437428463755090112369824095328405208342185323906823592531157261 : Int) * 1099511627776 ≤ (976652607187 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11707088761124111234185978250097444797606348937284869123021474568405810886747774706149780895263522113263611701756580460180969309296472128314990618637058488022387123960848318464 rfl
  have hBridge18 : (rup q11EdgeS003G018082E2AtanPositive.hi) = N3.frac (976652607187) 1099511627776 := root129_rup_cert (976652607187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082E2AtanValue.lo = N3.frac (976652607185) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G018082E2AtanValue.hi = N3.frac (976652607187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (976652607185 : Int) * 1099511627776 = (976652607185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082E2AtanPositive.lo) = q11EdgeS003G018082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (976652607187 : Int) * 1099511627776 = (976652607187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082E2AtanPositive.hi) = q11EdgeS003G018082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082E2 : EV := ⟨⟨((-414170351575 : Rat) / 1099511627776), ((-414170351573 : Rat) / 1099511627776)⟩, ⟨((-417385971075 : Rat) / 549755813888), ((-834771942149 : Rat) / 1099511627776)⟩, ⟨((976652607185 : Rat) / 1099511627776), ((976652607187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G018082E2AtU_exact : edge q11EdgeS003G018082E2U q11EdgeS003G018082Y = q11EdgeS003G018082E2 := by
  refine q11Edge082_exact q11EdgeS003G018082E2U q11EdgeS003G018082Y q11EdgeS003G018082E2LogArgument q11EdgeS003G018082E2AtanArgument q11EdgeS003G018082E2LogValue q11EdgeS003G018082E2AtanValue q11EdgeS003G018082E2
    q11EdgeS003G018082E2LogArgument_exact q11EdgeS003G018082E2AtanArgument_exact q11EdgeS003G018082E2LogValue_exact q11EdgeS003G018082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082E2U = N3.frac (1847129121966420603601) (5085978456903348245000) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (5085978456903348245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5085978456903348244999 rfl
  have hInt18 : (0 : Int) * 5085978456903348245000 ≤ (1847129121966420603601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847129121966420603601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082E2LogValue.lo = N3.frac (-417385971075) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G018082E2LogValue.hi = N3.frac (-834771942149) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-417385971075 : Int) * (549755813888 : Int) = (-417385971075 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) = N3.frac (-417385971075) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-834771942149 : Int) * (1099511627776 : Int) = (-834771942149 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) = N3.frac (-834771942149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082E2AtanValue.lo = N3.frac (976652607185) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G018082E2AtanValue.hi = N3.frac (976652607187) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-417385971075 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-967141784963 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) - (1 : Rat)) = N3.frac (-967141784963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1847129121966420603601 : Int) * (-967141784963 : Int) * (2796046225991734546582271426560000 : Int) = (-1786435756075742955114691005451763 : Int) * 5085978456903348245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1786435756075742955114691005451763) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (976652607185 : Int) * (8737644456224170458069598208 : Int) = (2291265666491026542202734375 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.lo) = N3.frac (2291265666491026542202734375) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2796046225991734546582271426560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1786435756075742955114691005451763 : Int) * 8737644456224170458069598208 + (2291265666491026542202734375 : Int) * 2796046225991734546582271426560000) * (2796046225991734546582271426560000 : Int) = (-1053230742798614461609816005451763 : Int) * 2796046225991734546582271426560000 * 8737644456224170458069598208 := rfl
  have hBridge57 : ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.lo)) = N3.frac (-1053230742798614461609816005451763) (2796046225991734546582271426560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-834771942149 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1934283569925 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1934283569925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1847129121966420603601 : Int) * (-1934283569925 : Int) * (223683698079338763726581714124800 : Int) = (-142914860485985551244296623611997 : Int) * 5085978456903348245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) - (1 : Rat))) = N3.frac (-142914860485985551244296623611997) (223683698079338763726581714124800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (976652607187 : Int) * (8737644456224170458069598208 : Int) = (2291265666495718621350703125 : Int) * 1017195691380669649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.hi) = N3.frac (2291265666495718621350703125) (8737644456224170458069598208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8737644456224170458069598208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-142914860485985551244296623611997 : Int) * 8737644456224170458069598208 + (2291265666495718621350703125 : Int) * 223683698079338763726581714124800) * (223683698079338763726581714124800 : Int) = (-84258459423695154537718623611997 : Int) * 223683698079338763726581714124800 * 8737644456224170458069598208 := rfl
  have hBridge77 : ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.hi)) = N3.frac (-84258459423695154537718623611997) (223683698079338763726581714124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2796046225991734546582271426560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-414170351575 : Int) * 2796046225991734546582271426560000 ≤ (-1053230742798614461609816005451763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 718423759989913866305966453030912 rfl
  have hInt80 : (-1053230742798614461609816005451763 : Int) * 1099511627776 < ((-414170351575 : Int)+1) * 2796046225991734546582271426560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077622466001820680276304973529087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.lo))) = N3.frac (-414170351575) 1099511627776 := root129_rdn_cert (-414170351575 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (223683698079338763726581714124800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-414170351573 : Int)-1) * 223683698079338763726581714124800 < (-84258459423695154537718623611997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47098087513990311210887600406527 rfl
  have hInt84 : (-84258459423695154537718623611997 : Int) * 1099511627776 ≤ (-414170351573 : Int) * 223683698079338763726581714124800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176585610565348452515694113718272 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.hi))) = N3.frac (-414170351573) 1099511627776 := root129_rup_cert (-414170351573 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082E2.g.lo = N3.frac (-414170351575) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-414170351575 : Int) * 1099511627776 = (-414170351575 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.lo))) = q11EdgeS003G018082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082E2.g.hi = N3.frac (-414170351573) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-414170351573 : Int) * 1099511627776 = (-414170351573 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082E2AtanValue.hi))) = q11EdgeS003G018082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082E2.l.lo = N3.frac (-417385971075) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-417385971075 : Int) * 549755813888 = (-417385971075 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.lo) = q11EdgeS003G018082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082E2.l.hi = N3.frac (-834771942149) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-834771942149 : Int) * 1099511627776 = (-834771942149 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082E2LogValue.hi) = q11EdgeS003G018082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082E2.a.lo = N3.frac (976652607185) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (976652607185 : Int) * 1099511627776 = (976652607185 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G018082E2AtanValue.lo = q11EdgeS003G018082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082E2.a.hi = N3.frac (976652607187) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (976652607187 : Int) * 1099511627776 = (976652607187 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G018082E2AtanValue.hi = q11EdgeS003G018082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082E2_exact : edge (q11EdgeS003G018082X - 2) q11EdgeS003G018082Y = q11EdgeS003G018082E2 := by
  rw [q11EdgeS003G018082E2U_exact]
  exact q11EdgeS003G018082E2AtU_exact

end Li2Lean.P0.Q11Data
end
