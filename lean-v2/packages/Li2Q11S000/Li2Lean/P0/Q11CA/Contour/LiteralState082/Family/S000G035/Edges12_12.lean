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
def q11EdgeS000G035082F03U : Rat := ((295444233904187443629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082F03LogArgument : Rat := ((87297019734015751318981216330346052689641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082F03AtanArgument : Rat := ((295444233904187443629 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082F03U_exact : q11EdgeS000G035082X + frequencyEdge 3 = q11EdgeS000G035082F03U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 2 + (7 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (295444233904187443629 : Int) * 50037086961665605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G035082X + frequencyEdge 3) = N3.frac (295444233904187443629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082F03U = N3.frac (295444233904187443629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (295444233904187443629 : Int) * 50037086961665605000 = (295444233904187443629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X + frequencyEdge 3) = q11EdgeS000G035082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082F03LogArgument_exact : q11EdgeS000G035082F03U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082F03LogArgument := by
  have hBridge1 : q11EdgeS000G035082F03U = N3.frac (295444233904187443629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (295444233904187443629 : Int) * (295444233904187443629 : Int) * (2503710071609286086054795840016025000000 : Int) = (87287295347232221359956216330346052689641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082F03U * q11EdgeS000G035082F03U) = N3.frac (87287295347232221359956216330346052689641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03U ^ 2) = (q11EdgeS000G035082F03U * q11EdgeS000G035082F03U) := pow_two q11EdgeS000G035082F03U
  have hBridge8 : (q11EdgeS000G035082F03U ^ 2) = N3.frac (87287295347232221359956216330346052689641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87287295347232221359956216330346052689641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082F03U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082F03LogArgument = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 = (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082F03U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082F03AtanArgument_exact : q11EdgeS000G035082F03U / q11EdgeS000G035082Y = q11EdgeS000G035082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G035082F03U = N3.frac (295444233904187443629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (295444233904187443629 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (295444233904187443629 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082F03U / q11EdgeS000G035082Y) = N3.frac (295444233904187443629) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082F03AtanArgument = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (295444233904187443629 : Int) * 3118394905000000000 = (295444233904187443629 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082F03U / q11EdgeS000G035082Y) = q11EdgeS000G035082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082F03LogK : Int := 5
def q11EdgeS000G035082F03LogDown : Rat := ((599011601299 : Rat) / 549755813888)
def q11EdgeS000G035082F03LogUp : Rat := ((1198023202599 : Rat) / 1099511627776)
def q11EdgeS000G035082F03LogY : Rat := ((49255787411 : Rat) / 1148767415187)
theorem q11EdgeS000G035082F03LogK_exact : logRed q11EdgeS000G035082F03LogArgument = q11EdgeS000G035082F03LogK := by
  have hBridge1 : q11EdgeS000G035082F03LogArgument = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1014415343034966017264109260149239944039 : Int) * 87297019734015751318981216330346052689641 + (35369684862309893782435306109957674828491 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082F03LogArgument.num = (87297019734015751318981216330346052689641 : Int) ∧ q11EdgeS000G035082F03LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-1014415343034966017264109260149239944039) (35369684862309893782435306109957674828491) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 87297019734015751318981216330346052689641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (87297019734015751318981216330346052689641 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 87297019734015751318981216330346052689641 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160237444582994309507506933761025600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87297019734015751318981216330346052689641 : Int) * 1 * (160237444582994309507506933761025600000000 : Int) = (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082F03LogArgument / pow2z (6 : Int)) = N3.frac (87297019734015751318981216330346052689641) (160237444582994309507506933761025600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160237444582994309507506933761025600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160237444582994309507506933761025599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (87297019734015751318981216330346052689641 : Int) * 3 ≤ (4 : Int) * 160237444582994309507506933761025600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379058719129929984073084086053064241931077 rfl
  have hBridge42 : (q11EdgeS000G035082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (160237444582994309507506933761025600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160237444582994309507506933761025599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (87297019734015751318981216330346052689641 : Int) * 3 < (2 : Int) * 160237444582994309507506933761025600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58583829963941365058070218531013041931076 rfl
  have hBridge46 : (q11EdgeS000G035082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 130 = 6 := rfl
  have he : (Nat.log2 q11EdgeS000G035082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 87297019734015751318981216330346052689641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS000G035082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS000G035082F03LogDown_exact : rdn (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK) = q11EdgeS000G035082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogArgument = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80118722291497154753753466880512800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87297019734015751318981216330346052689641 : Int) * 1 * (80118722291497154753753466880512800000000 : Int) = (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK) = N3.frac (87297019734015751318981216330346052689641) (80118722291497154753753466880512800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80118722291497154753753466880512800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198023202598 : Int) * 80118722291497154753753466880512800000000 ≤ (87297019734015751318981216330346052689641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22058647660107719809712485631184443068416 rfl
  have hInt18 : (87297019734015751318981216330346052689641 : Int) * 1099511627776 < ((1198023202598 : Int)+1) * 80118722291497154753753466880512800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58060074631389434944040981249328356931583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK)) = N3.frac (1198023202598) 1099511627776 := root129_rdn_cert (1198023202598 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F03LogDown = N3.frac (599011601299) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198023202598 : Int) * 549755813888 = (599011601299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK)) = q11EdgeS000G035082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F03LogUp_exact : rup (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK) = q11EdgeS000G035082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G035082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogArgument = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80118722291497154753753466880512800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87297019734015751318981216330346052689641 : Int) * 1 * (80118722291497154753753466880512800000000 : Int) = (87297019734015751318981216330346052689641 : Int) * 2503710071609286086054795840016025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK) = N3.frac (87297019734015751318981216330346052689641) (80118722291497154753753466880512800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80118722291497154753753466880512800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198023202599 : Int)-1) * 80118722291497154753753466880512800000000 < (87297019734015751318981216330346052689641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22058647660107719809712485631184443068415 rfl
  have hInt18 : (87297019734015751318981216330346052689641 : Int) * 1099511627776 ≤ (1198023202599 : Int) * 80118722291497154753753466880512800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58060074631389434944040981249328356931584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK)) = N3.frac (1198023202599) 1099511627776 := root129_rup_cert (1198023202599 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F03LogUp = N3.frac (1198023202599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198023202599 : Int) * 1099511627776 = (1198023202599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082F03LogArgument / pow2z q11EdgeS000G035082F03LogK)) = q11EdgeS000G035082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F03LogY_exact : logCoordinate q11EdgeS000G035082F03LogDown = q11EdgeS000G035082F03LogY := by
  have hBridge1 : q11EdgeS000G035082F03LogDown = N3.frac (599011601299) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599011601299 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49255787411 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082F03LogDown - (1 : Rat)) = N3.frac (49255787411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599011601299 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148767415187 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082F03LogDown + (1 : Rat)) = N3.frac (1148767415187) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49255787411 : Int) * 549755813888 * (1148767415187 : Int) = (49255787411 : Int) * 549755813888 * (1148767415187 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082F03LogDown - (1 : Rat)) / (q11EdgeS000G035082F03LogDown + (1 : Rat))) = N3.frac (49255787411) (1148767415187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082F03LogDown = ((q11EdgeS000G035082F03LogDown - (1 : Rat)) / (q11EdgeS000G035082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082F03LogDown = N3.frac (49255787411) (1148767415187) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt23 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49255787411 : Int) * 1148767415187 = (49255787411 : Int) * 1148767415187 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082F03LogDown = q11EdgeS000G035082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082F03LogH0 : Rat := ((24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796 : Rat) / 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855)
def q11EdgeS000G035082F03LogH1 : Rat := ((6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621 : Rat) / 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295)
def q11EdgeS000G035082F03LogH2 : Rat := ((2812636259656033335556783887475346615157815337588198937932165174525912736 : Rat) / 14044711736252975413995181808088972401260545950528230864035369687715754055)
def q11EdgeS000G035082F03LogH3 : Rat := ((304510348310632693716500567318917381820532972185 : Rat) / 2128524281948385723063861816576188697799532435619)
def q11EdgeS000G035082F03LogH4 : Rat := ((179483549499888052536308 : Rat) / 1612925812905514846743851)
def q11EdgeS000G035082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F03LogP1 : Rat := ((2426132593477626082921 : Rat) / 1319666574195421238244969)
def q11EdgeS000G035082F03LogP2 : Rat := ((5886119361134472063311244163392457967892241 : Rat) / 1741519867048679227961341486289608934563253810961)
def q11EdgeS000G035082F03LogP3 : Rat := ((14280506031148044262711485866530113992902076803949419655458515961 : Rat) / 2298225556841395976835575204960013665660816610086437777751242312535305209)
def q11EdgeS000G035082F03LogP4 : Rat := ((34646401133522085551757946814096371830971530955968387890538992105040673267664188002081 : Rat) / 3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521)
def q11EdgeS000G035082F03LogP5 : Rat := ((84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601 : Rat) / 4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849)
def q11EdgeS000G035082F03LogP6 : Rat := ((203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521 : Rat) / 5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681)
theorem q11EdgeS000G035082F03LogH6_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 6 0 = q11EdgeS000G035082F03LogH6 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082F03LogH5_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 5 1 = q11EdgeS000G035082F03LogH5 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1319666574195421238244969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH6)) = q11EdgeS000G035082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 5 0 q11EdgeS000G035082F03LogH6 q11EdgeS000G035082F03LogH5 q11EdgeS000G035082F03LogH6_exact hBridge32
theorem q11EdgeS000G035082F03LogH4_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 4 2 = q11EdgeS000G035082F03LogH4 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH4 = N3.frac (179483549499888052536308) (1612925812905514846743851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14516332316149633620694659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (1 : Int) * (14516332316149633620694659 : Int) = (2426132593477626082921 : Int) * 1319666574195421238244969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH5) = N3.frac (2426132593477626082921) (14516332316149633620694659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14516332316149633620694659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1612925812905514846743851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14516332316149633620694659 + (2426132593477626082921 : Int) * 9) * (1612925812905514846743851 : Int) = (179483549499888052536308 : Int) * 9 * 14516332316149633620694659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH5)) = N3.frac (179483549499888052536308) (1612925812905514846743851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1612925812905514846743851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1612925812905514846743851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (179483549499888052536308 : Int) * 1612925812905514846743851 = (179483549499888052536308 : Int) * 1612925812905514846743851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH5)) = q11EdgeS000G035082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 4 1 q11EdgeS000G035082F03LogH5 q11EdgeS000G035082F03LogH4 q11EdgeS000G035082F03LogH5_exact hBridge32
theorem q11EdgeS000G035082F03LogH3_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 3 3 = q11EdgeS000G035082F03LogH3 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH3 = N3.frac (304510348310632693716500567318917381820532972185) (2128524281948385723063861816576188697799532435619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH4 = N3.frac (179483549499888052536308) (1612925812905514846743851) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1612925812905514846743851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (179483549499888052536308 : Int) * (2128524281948385723063861816576188697799532435619 : Int) = (435450889434733278806022093747567849171195668 : Int) * 1319666574195421238244969 * 1612925812905514846743851 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH4) = N3.frac (435450889434733278806022093747567849171195668) (2128524281948385723063861816576188697799532435619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2128524281948385723063861816576188697799532435619 + (435450889434733278806022093747567849171195668 : Int) * 7) * (2128524281948385723063861816576188697799532435619 : Int) = (304510348310632693716500567318917381820532972185 : Int) * 7 * 2128524281948385723063861816576188697799532435619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH4)) = N3.frac (304510348310632693716500567318917381820532972185) (2128524281948385723063861816576188697799532435619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304510348310632693716500567318917381820532972185 : Int) * 2128524281948385723063861816576188697799532435619 = (304510348310632693716500567318917381820532972185 : Int) * 2128524281948385723063861816576188697799532435619 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH4)) = q11EdgeS000G035082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 3 2 q11EdgeS000G035082F03LogH4 q11EdgeS000G035082F03LogH3 q11EdgeS000G035082F03LogH4_exact hBridge32
theorem q11EdgeS000G035082F03LogH2_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 2 4 = q11EdgeS000G035082F03LogH2 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH2 = N3.frac (2812636259656033335556783887475346615157815337588198937932165174525912736) (14044711736252975413995181808088972401260545950528230864035369687715754055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH3 = N3.frac (304510348310632693716500567318917381820532972185) (2128524281948385723063861816576188697799532435619) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2128524281948385723063861816576188697799532435619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2808942347250595082799036361617794480252109190105646172807073937543150811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (304510348310632693716500567318917381820532972185 : Int) * (2808942347250595082799036361617794480252109190105646172807073937543150811 : Int) = (738782481087650551549505171510426981141229496510553025018247396552385 : Int) * 1319666574195421238244969 * 2128524281948385723063861816576188697799532435619 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH3) = N3.frac (738782481087650551549505171510426981141229496510553025018247396552385) (2808942347250595082799036361617794480252109190105646172807073937543150811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2808942347250595082799036361617794480252109190105646172807073937543150811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14044711736252975413995181808088972401260545950528230864035369687715754055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2808942347250595082799036361617794480252109190105646172807073937543150811 + (738782481087650551549505171510426981141229496510553025018247396552385 : Int) * 5) * (14044711736252975413995181808088972401260545950528230864035369687715754055 : Int) = (2812636259656033335556783887475346615157815337588198937932165174525912736 : Int) * 5 * 2808942347250595082799036361617794480252109190105646172807073937543150811 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH3)) = N3.frac (2812636259656033335556783887475346615157815337588198937932165174525912736) (14044711736252975413995181808088972401260545950528230864035369687715754055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14044711736252975413995181808088972401260545950528230864035369687715754055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14044711736252975413995181808088972401260545950528230864035369687715754055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2812636259656033335556783887475346615157815337588198937932165174525912736 : Int) * 14044711736252975413995181808088972401260545950528230864035369687715754055 = (2812636259656033335556783887475346615157815337588198937932165174525912736 : Int) * 14044711736252975413995181808088972401260545950528230864035369687715754055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH3)) = q11EdgeS000G035082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 2 3 q11EdgeS000G035082F03LogH3 q11EdgeS000G035082F03LogH2 q11EdgeS000G035082F03LogH3_exact hBridge32
theorem q11EdgeS000G035082F03LogH1_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 1 5 = q11EdgeS000G035082F03LogH1 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH1 = N3.frac (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621) (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH2 = N3.frac (2812636259656033335556783887475346615157815337588198937932165174525912736) (14044711736252975413995181808088972401260545950528230864035369687715754055) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14044711736252975413995181808088972401260545950528230864035369687715754055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (2812636259656033335556783887475346615157815337588198937932165174525912736 : Int) * (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) = (6823828503148501883869903056527767585749980264952610839417316667056682667804586481307945981856 : Int) * 1319666574195421238244969 * 14044711736252975413995181808088972401260545950528230864035369687715754055 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH2) = N3.frac (6823828503148501883869903056527767585749980264952610839417316667056682667804586481307945981856) (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 + (6823828503148501883869903056527767585749980264952610839417316667056682667804586481307945981856 : Int) * 3) * (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) = (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621 : Int) * 3 * 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH2)) = N3.frac (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621) (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621 : Int) * 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 = (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621 : Int) * 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH2)) = q11EdgeS000G035082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 1 4 q11EdgeS000G035082F03LogH2 q11EdgeS000G035082F03LogH1 q11EdgeS000G035082F03LogH2_exact hBridge32
theorem q11EdgeS000G035082F03LogH0_exact : hsum (q11EdgeS000G035082F03LogY ^ 2) 0 6 = q11EdgeS000G035082F03LogH0 := by
  have hBridge1 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt2 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge6 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge8 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F03LogH0 = N3.frac (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796) (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F03LogH1 = N3.frac (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621) (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295) := rfl
  have hInt19 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2426132593477626082921 : Int) * (6184936036017545375279022621420713029290706329948645959171125463655673631428279285335194827681621 : Int) * (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) = (15005474905556475526820850421036990367752470571234769981125526312434006277711716861735139615045253719219205217933694941 : Int) * 1319666574195421238244969 * 18534336622543190620185458155092555785114869049051080044995124440965850846281424096561660645099295 := rfl
  have hBridge23 : ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH1) = N3.frac (15005474905556475526820850421036990367752470571234769981125526312434006277711716861735139615045253719219205217933694941) (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 + (15005474905556475526820850421036990367752470571234769981125526312434006277711716861735139615045253719219205217933694941 : Int) * 1) * (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) = (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796 : Int) * 1 * 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH1)) = N3.frac (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796) (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796 : Int) * 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 = (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796 : Int) * 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F03LogY ^ 2) * q11EdgeS000G035082F03LogH1)) = q11EdgeS000G035082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 0 5 q11EdgeS000G035082F03LogH1 q11EdgeS000G035082F03LogH0 q11EdgeS000G035082F03LogH1_exact hBridge32
theorem q11EdgeS000G035082F03LogP0_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F03LogP0 := by
  have hBridge1 : q11EdgeS000G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082F03LogP1_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F03LogP1 := by
  have hBridge1 : q11EdgeS000G035082F03LogP1 = N3.frac (2426132593477626082921) (1319666574195421238244969) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2426132593477626082921 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP0 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2426132593477626082921 : Int) * 1319666574195421238244969 = (2426132593477626082921 : Int) * 1319666574195421238244969 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP0 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 0 q11EdgeS000G035082F03LogP0 q11EdgeS000G035082F03LogP1 q11EdgeS000G035082F03LogP0_exact hBridge19
theorem q11EdgeS000G035082F03LogP2_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F03LogP2 := by
  have hBridge1 : q11EdgeS000G035082F03LogP2 = N3.frac (5886119361134472063311244163392457967892241) (1741519867048679227961341486289608934563253810961) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP1 = N3.frac (2426132593477626082921) (1319666574195421238244969) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1741519867048679227961341486289608934563253810961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2426132593477626082921 : Int) * (2426132593477626082921 : Int) * (1741519867048679227961341486289608934563253810961 : Int) = (5886119361134472063311244163392457967892241 : Int) * 1319666574195421238244969 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP1 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (5886119361134472063311244163392457967892241) (1741519867048679227961341486289608934563253810961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1741519867048679227961341486289608934563253810961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1741519867048679227961341486289608934563253810961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5886119361134472063311244163392457967892241 : Int) * 1741519867048679227961341486289608934563253810961 = (5886119361134472063311244163392457967892241 : Int) * 1741519867048679227961341486289608934563253810961 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP1 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 1 q11EdgeS000G035082F03LogP1 q11EdgeS000G035082F03LogP2 q11EdgeS000G035082F03LogP1_exact hBridge19
theorem q11EdgeS000G035082F03LogP3_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F03LogP3 := by
  have hBridge1 : q11EdgeS000G035082F03LogP3 = N3.frac (14280506031148044262711485866530113992902076803949419655458515961) (2298225556841395976835575204960013665660816610086437777751242312535305209) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP2 = N3.frac (5886119361134472063311244163392457967892241) (1741519867048679227961341486289608934563253810961) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (1741519867048679227961341486289608934563253810961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2298225556841395976835575204960013665660816610086437777751242312535305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5886119361134472063311244163392457967892241 : Int) * (2426132593477626082921 : Int) * (2298225556841395976835575204960013665660816610086437777751242312535305209 : Int) = (14280506031148044262711485866530113992902076803949419655458515961 : Int) * 1741519867048679227961341486289608934563253810961 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP2 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (14280506031148044262711485866530113992902076803949419655458515961) (2298225556841395976835575204960013665660816610086437777751242312535305209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2298225556841395976835575204960013665660816610086437777751242312535305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2298225556841395976835575204960013665660816610086437777751242312535305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14280506031148044262711485866530113992902076803949419655458515961 : Int) * 2298225556841395976835575204960013665660816610086437777751242312535305209 = (14280506031148044262711485866530113992902076803949419655458515961 : Int) * 2298225556841395976835575204960013665660816610086437777751242312535305209 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP2 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 2 q11EdgeS000G035082F03LogP2 q11EdgeS000G035082F03LogP3 q11EdgeS000G035082F03LogP2_exact hBridge19
theorem q11EdgeS000G035082F03LogP4_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F03LogP4 := by
  have hBridge1 : q11EdgeS000G035082F03LogP4 = N3.frac (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081) (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP3 = N3.frac (14280506031148044262711485866530113992902076803949419655458515961) (2298225556841395976835575204960013665660816610086437777751242312535305209) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (2298225556841395976835575204960013665660816610086437777751242312535305209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14280506031148044262711485866530113992902076803949419655458515961 : Int) * (2426132593477626082921 : Int) * (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 : Int) = (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081 : Int) * 2298225556841395976835575204960013665660816610086437777751242312535305209 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP3 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081) (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081 : Int) * 3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 = (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081 : Int) * 3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP3 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 3 q11EdgeS000G035082F03LogP3 q11EdgeS000G035082F03LogP4 q11EdgeS000G035082F03LogP3_exact hBridge19
theorem q11EdgeS000G035082F03LogP5_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F03LogP5 := by
  have hBridge1 : q11EdgeS000G035082F03LogP5 = N3.frac (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601) (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP4 = N3.frac (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081) (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34646401133522085551757946814096371830971530955968387890538992105040673267664188002081 : Int) * (2426132593477626082921 : Int) * (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 : Int) = (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601 : Int) * 3032891447325249374212165879924236401200614935299267643726474908521684683936960306710089923743521 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP4 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601) (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601 : Int) * 4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 = (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601 : Int) * 4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP4 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 4 q11EdgeS000G035082F03LogP4 q11EdgeS000G035082F03LogP5 q11EdgeS000G035082F03LogP4_exact hBridge19
theorem q11EdgeS000G035082F03LogP6_exact : (q11EdgeS000G035082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F03LogP6 := by
  have hBridge1 : q11EdgeS000G035082F03LogP6 = N3.frac (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521) (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681) := rfl
  have hBridge2 : q11EdgeS000G035082F03LogP5 = N3.frac (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601) (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849) := rfl
  have hBridge3 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hInt4 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge8 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge10 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge9.trans hBridge8
  have hInt11 : (4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84056763036738101503168191238968516684517419571208210779268840717870125919889820442947309412697073026558601 : Int) * (2426132593477626082921 : Int) * (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 : Int) = (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521 : Int) * 4002405466198304707461089302206398176006038685526065320088755959141471986974636442576341653332032322130802486828524595849 * 1319666574195421238244969 := rfl
  have hBridge15 : (q11EdgeS000G035082F03LogP5 * (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521) (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521 : Int) * 5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 = (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521 : Int) * 5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 := rfl
  have hBridge19 : (q11EdgeS000G035082F03LogP5 * (q11EdgeS000G035082F03LogY ^ 2)) = q11EdgeS000G035082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03LogY ^ 2) 5 q11EdgeS000G035082F03LogP5 q11EdgeS000G035082F03LogP6 q11EdgeS000G035082F03LogP5_exact hBridge19
def q11EdgeS000G035082F03LogPositive : QI := ⟨((1952481227593 : Rat) / 549755813888), ((976240613797 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082F03LogPositive_exact : logPos q11EdgeS000G035082F03LogArgument q11EdgeS000G035082F03LogK = q11EdgeS000G035082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082F03LogArgument q11EdgeS000G035082F03LogK q11EdgeS000G035082F03LogDown q11EdgeS000G035082F03LogUp q11EdgeS000G035082F03LogY q11EdgeS000G035082F03LogH0 q11EdgeS000G035082F03LogP6 q11EdgeS000G035082F03LogPositive
    q11EdgeS000G035082F03LogDown_exact q11EdgeS000G035082F03LogUp_exact q11EdgeS000G035082F03LogY_exact q11EdgeS000G035082F03LogH0_exact q11EdgeS000G035082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03LogDown = N3.frac (599011601299) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082F03LogUp = N3.frac (1198023202599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F03LogY = N3.frac (49255787411) (1148767415187) := rfl
  have hBridge7 : q11EdgeS000G035082F03LogH0 = N3.frac (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796) (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855) := rfl
  have hBridge8 : q11EdgeS000G035082F03LogP6 = N3.frac (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521) (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599011601299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599011601298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148767415187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148767415186 rfl
  have hInt15 : (0 : Int) * 1148767415187 ≤ (49255787411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49255787411 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G035082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49255787411 : Int) * (24474149990561863021122366586126803621515766659897189503856856387732540593344934421494934132199687222296345513614472891796 : Int) * (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) = (1205493529000042781412505491183471661070325508184577505318353882808911407792725891258890744429075563622121893860798082971126181980156 : Int) * 1148767415187 * 24459144515656306545595545735705766631148014189325954733875730861420106587067222704633198992584641968577126308396539196855 := rfl
  have hBridge21 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0) = N3.frac (1205493529000042781412505491183471661070325508184577505318353882808911407792725891258890744429075563622121893860798082971126181980156) (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1205493529000042781412505491183471661070325508184577505318353882808911407792725891258890744429075563622121893860798082971126181980156 : Int) * (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) = (2410987058000085562825010982366943322140651016369155010636707765617822815585451782517781488858151127244243787721596165942252363960312 : Int) * 1 * 28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) = N3.frac (2410987058000085562825010982366943322140651016369155010636707765617822815585451782517781488858151127244243787721596165942252363960312) (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6067606499992808555026120296894149999218530200359704387946642212588167303585046043490032400939454033678328966167676857522507260484590067593248785353138413347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49255787411 : Int) * (203932852505655666934034561763630895282085172574432013597784904320765335379723778274674171129867009460617672522219463796491753521 : Int) * (6067606499992808555026120296894149999218530200359704387946642212588167303585046043490032400939454033678328966167676857522507260484590067593248785353138413347 : Int) = (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 1148767415187 * 5281840710118944610066153081833174535957504123787887138841161609397555973179917430462099102491553089110216917585590024708353975956158082782533681 := rfl
  have hBridge31 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) = N3.frac (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131) (6067606499992808555026120296894149999218530200359704387946642212588167303585046043490032400939454033678328966167676857522507260484590067593248785353138413347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148767415187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49255787411 : Int) * (49255787411 : Int) * (1319666574195421238244969 : Int) = (2426132593477626082921 : Int) * 1148767415187 * 1148767415187 := rfl
  have hBridge36 : (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) = N3.frac (2426132593477626082921) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G035082F03LogY ^ 2) = (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogY) := pow_two q11EdgeS000G035082F03LogY
  have hBridge38 : (q11EdgeS000G035082F03LogY ^ 2) = N3.frac (2426132593477626082921) (1319666574195421238244969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1319666574195421238244969 - (2426132593477626082921 : Int) * 1) * (1319666574195421238244969 : Int) = (1317240441601943612162048 : Int) * 1 * 1319666574195421238244969 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2)) = N3.frac (1317240441601943612162048) (1319666574195421238244969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6067606499992808555026120296894149999218530200359704387946642212588167303585046043490032400939454033678328966167676857522507260484590067593248785353138413347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1319666574195421238244969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6056451547535969756891511735430999930342408553178913787140733447400023152886282748369474908811336544181121639556207768353292859264773658411277964411744026624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317240441601943612162048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 1319666574195421238244969 * (6056451547535969756891511735430999930342408553178913787140733447400023152886282748369474908811336544181121639556207768353292859264773658411277964411744026624 : Int) = (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 6067606499992808555026120296894149999218530200359704387946642212588167303585046043490032400939454033678328966167676857522507260484590067593248785353138413347 * (1317240441601943612162048 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))) = N3.frac (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131) (6056451547535969756891511735430999930342408553178913787140733447400023152886282748369474908811336544181121639556207768353292859264773658411277964411744026624) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6056451547535969756891511735430999930342408553178913787140733447400023152886282748369474908811336544181121639556207768353292859264773658411277964411744026624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * (3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 : Int) = (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 1 * 6056451547535969756891511735430999930342408553178913787140733447400023152886282748369474908811336544181121639556207768353292859264773658411277964411744026624 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2)))) = N3.frac (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131) (3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G035082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G035082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G035082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G035082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198023202599 : Int) * 549755813888 - (599011601299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198023202598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599011601299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198023202598 : Int) = (1 : Int) * 1099511627776 * (599011601299 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) / q11EdgeS000G035082F03LogDown) = N3.frac (1) (1198023202598) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2410987058000085562825010982366943322140651016369155010636707765617822815585451782517781488858151127244243787721596165942252363960312 : Int) * 3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 - (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885) * (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) = (14291323456394715392750393261004579642567254513950520964117955571946721117540336918638806043847262158259069141297513982083708869544517879590566387034661048187 : Int) * 28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 * 3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) = N3.frac (14291323456394715392750393261004579642567254513950520964117955571946721117540336918638806043847262158259069141297513982083708869544517879590566387034661048187) (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G035082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((14291323456394715392750393261004579642567254513950520964117955571946721117540336918638806043847262158259069141297513982083708869544517879590566387034661048187 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) * (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Int) = (11282310804035378090337778426122140120372191283927075032968780659300833654059271293170493916874434806624820912349170629225307214108272421089183201464566248137508125463092047 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogK : Rat) * L2.lo)) = N3.frac (11282310804035378090337778426122140120372191283927075032968780659300833654059271293170493916874434806624820912349170629225307214108272421089183201464566248137508125463092047) (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2410987058000085562825010982366943322140651016369155010636707765617822815585451782517781488858151127244243787721596165942252363960312 : Int) * 3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 + (10044873229137394205670228534755952609485990137121470835845154507728592712281791382599051338465363090694509854504058082646408779044986724131 : Int) * 28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885) * (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) = (14291323456394716497686448466117942266292393337105308007576870655308513060507332768784004394844314244154716372487453958479792864990906970695532081983200702597 : Int) * 28097868222935782323259104034347353786034141102679976265445389808144060744135245789412359175658471534556184665549107747787447309636885 * 3028225773767984878445755867715499965171204276589456893570366723700011576443141374184737454405668272090560819778103884176646429632386829205638982205872013312 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) = N3.frac (14291323456394716497686448466117942266292393337105308007576870655308513060507332768784004394844314244154716372487453958479792864990906970695532081983200702597) (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198023202598 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((14291323456394716497686448466117942266292393337105308007576870655308513060507332768784004394844314244154716372487453958479792864990906970695532081983200702597 : Int) * 1198023202598 + (1 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) * (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) = (14291323456533739195407208965276874076552367981193170504623800432476807137550475693350312841589662093301459142478672099038849638229760823237986156913481232517 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 * 1198023202598 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) / q11EdgeS000G035082F03LogDown)) = N3.frac (14291323456533739195407208965276874076552367981193170504623800432476807137550475693350312841589662093301459142478672099038849638229760823237986156913481232517) (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G035082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((14291323456533739195407208965276874076552367981193170504623800432476807137550475693350312841589662093301459142478672099038849638229760823237986156913481232517 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160) * (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Int) = (11282310804038029758952920824804896358843369268753437872303801221217035944894499061567424801832020404863636082659052161737591397498398106052333178920234250501887068336219313 : Int) * 166552417557239168314516572724352498084416235212420129146370169803500636704372775580160559992311754964980845087795713629715553629781275606310144021322960732160 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) / q11EdgeS000G035082F03LogDown)) + ((q11EdgeS000G035082F03LogK : Rat) * L2.hi)) = N3.frac (11282310804038029758952920824804896358843369268753437872303801221217035944894499061567424801832020404863636082659052161737591397498398106052333178920234250501887068336219313) (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904962455186 : Int) * 3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 ≤ (11282310804035378090337778426122140120372191283927075032968780659300833654059271293170493916874434806624820912349170629225307214108272421089183201464566248137508125463092047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899565750780579370644852725811270450606511525327623683969746344941247823168150040245936628230379481961974900915680719295008202263121655064407443332892108350770407089897472 rfl
  have hInt114 : (11282310804035378090337778426122140120372191283927075032968780659300833654059271293170493916874434806624820912349170629225307214108272421089183201464566248137508125463092047 : Int) * 1099511627776 < ((3904962455186 : Int)+1) * 3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2277169508413588115822824824015399205849791789118255854497091915776156288777436652185714677775322631475312336018899389914349128627176723046671658636311091649229592910102527 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogK : Rat) * L2.lo))) = N3.frac (3904962455186) 1099511627776 := root129_rdn_cert (3904962455186 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904962455188 : Int)-1) * 3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 < (11282310804038029758952920824804896358843369268753437872303801221217035944894499061567424801832020404863636082659052161737591397498398106052333178920234250501887068336219313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638370966944162341887645159648340550799842405727363580416682588565293945047970750097419160639104061545197814284149805261644790432821565652556498460197066081044894358437887 rfl
  have hInt118 : (11282310804038029758952920824804896358843369268753437872303801221217035944894499061567424801832020404863636082659052161737591397498398106052333178920234250501887068336219313 : Int) * 1099511627776 ≤ (3904962455188 : Int) * 3176735259194167486467677549826669656456303314445879538466838260717404111945586692431651306005702113437287236934580109209357330890298378111079101969203200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2538364292250005144580032390178329105656460908718515958050155672152110166897615942334232145366598051892089422650430303947712540457476812458522603509006133918955105641562112 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) / q11EdgeS000G035082F03LogDown)) + ((q11EdgeS000G035082F03LogK : Rat) * L2.hi))) = N3.frac (3904962455188) 1099511627776 := root129_rup_cert (3904962455188 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G035082F03LogPositive.lo = N3.frac (1952481227593) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G035082F03LogPositive.hi = N3.frac (976240613797) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904962455186 : Int) * 549755813888 = (1952481227593 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogK : Rat) * L2.lo))) = q11EdgeS000G035082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904962455188 : Int) * 274877906944 = (976240613797 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F03LogY * q11EdgeS000G035082F03LogP6) / ((1 : Rat) - (q11EdgeS000G035082F03LogY ^ 2))))) + ((q11EdgeS000G035082F03LogUp - q11EdgeS000G035082F03LogDown) / q11EdgeS000G035082F03LogDown)) + ((q11EdgeS000G035082F03LogK : Rat) * L2.hi))) = q11EdgeS000G035082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G035082F03LogValue : QI := ⟨((1952481227593 : Rat) / 549755813888), ((976240613797 : Rat) / 274877906944)⟩
theorem q11EdgeS000G035082F03LogValue_exact : logI q11EdgeS000G035082F03LogArgument = q11EdgeS000G035082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082F03LogArgument q11EdgeS000G035082F03LogK q11EdgeS000G035082F03LogPositive q11EdgeS000G035082F03LogValue q11EdgeS000G035082F03LogK_exact q11EdgeS000G035082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03LogArgument = N3.frac (87297019734015751318981216330346052689641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (87297019734015751318981216330346052689641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87297019734015751318981216330346052689640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F03LogPositive.lo = N3.frac (1952481227593) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G035082F03LogPositive.hi = N3.frac (976240613797) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G035082F03LogValue.lo = N3.frac (1952481227593) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G035082F03LogValue.hi = N3.frac (976240613797) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1952481227593 : Int) * 549755813888 = (1952481227593 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G035082F03LogPositive.lo = q11EdgeS000G035082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (976240613797 : Int) * 274877906944 = (976240613797 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G035082F03LogPositive.hi = q11EdgeS000G035082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082F03AtanMagnitude : Rat := ((295444233904187443629 : Rat) / 3118394905000000000)
def q11EdgeS000G035082F03AtanReduced : Rat := ((3118394905000000000 : Rat) / 295444233904187443629)
def q11EdgeS000G035082F03AtanRatio : Rat := ((3118394905000000000 : Rat) / 295444233904187443629)
def q11EdgeS000G035082F03AtanDown : Rat := ((11605274581 : Rat) / 1099511627776)
def q11EdgeS000G035082F03AtanUp : Rat := ((5802637291 : Rat) / 549755813888)
def q11EdgeS000G035082F03AtanIndex : Nat := 0
theorem q11EdgeS000G035082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082F03AtanArgument = q11EdgeS000G035082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082F03AtanArgument = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (295444233904187443629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295444233904187443629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082F03AtanMagnitude = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (295444233904187443629 : Int) * 3118394905000000000 = (295444233904187443629 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082F03AtanArgument = q11EdgeS000G035082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082F03AtanMagnitude = q11EdgeS000G035082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G035082F03AtanMagnitude = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (295444233904187443629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292325838999187443628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (295444233904187443629 : Int) = (3118394905000000000 : Int) * 1 * (295444233904187443629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082F03AtanMagnitude) = N3.frac (3118394905000000000) (295444233904187443629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082F03AtanReduced = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hInt14 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 295444233904187443629 = (3118394905000000000 : Int) * 295444233904187443629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082F03AtanMagnitude) = q11EdgeS000G035082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082F03AtanIndex_exact : atIdx q11EdgeS000G035082F03AtanReduced = q11EdgeS000G035082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G035082F03AtanReduced = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (295444233904187443629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295444233904187443628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 295444233904187443629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270497074664187443628 rfl
  have hBridge13 : q11EdgeS000G035082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082F03AtanIndex]
theorem q11EdgeS000G035082F03AtanRatio_exact : (q11EdgeS000G035082F03AtanReduced - (q11EdgeS000G035082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082F03AtanReduced * ((q11EdgeS000G035082F03AtanIndex : Rat) / 4)) = q11EdgeS000G035082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G035082F03AtanReduced = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 295444233904187443629) * (295444233904187443629 : Int) = (3118394905000000000 : Int) * 295444233904187443629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082F03AtanReduced - ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (295444233904187443629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 295444233904187443629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082F03AtanReduced * ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082F03AtanReduced * ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (295444233904187443629 : Int) = (3118394905000000000 : Int) * 295444233904187443629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F03AtanReduced - ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F03AtanReduced * ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (295444233904187443629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082F03AtanRatio = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hInt35 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (295444233904187443629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 295444233904187443629 = (3118394905000000000 : Int) * 295444233904187443629 := rfl
  have hBridge38 : ((q11EdgeS000G035082F03AtanReduced - ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F03AtanReduced * ((q11EdgeS000G035082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082F03AtanDown_exact : rdn q11EdgeS000G035082F03AtanRatio = q11EdgeS000G035082F03AtanDown := by
  have hBridge1 : q11EdgeS000G035082F03AtanRatio = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hInt2 : 0 < (295444233904187443629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11605274581 : Int) * 295444233904187443629 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 213649952272995905551 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((11605274581 : Int)+1) * 295444233904187443629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81794281631191538077 rfl
  have hBridge5 : (rdn q11EdgeS000G035082F03AtanRatio) = N3.frac (11605274581) 1099511627776 := root129_rdn_cert (11605274581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11605274581 : Int) * 1099511627776 = (11605274581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082F03AtanRatio) = q11EdgeS000G035082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082F03AtanUp_exact : rup q11EdgeS000G035082F03AtanRatio = q11EdgeS000G035082F03AtanUp := by
  have hBridge1 : q11EdgeS000G035082F03AtanRatio = N3.frac (3118394905000000000) (295444233904187443629) := rfl
  have hInt2 : 0 < (295444233904187443629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11605274582 : Int)-1) * 295444233904187443629 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213649952272995905550 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (11605274582 : Int) * 295444233904187443629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81794281631191538078 rfl
  have hBridge5 : (rup q11EdgeS000G035082F03AtanRatio) = N3.frac (11605274582) 1099511627776 := root129_rup_cert (11605274582 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F03AtanUp = N3.frac (5802637291) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11605274582 : Int) * 549755813888 = (5802637291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082F03AtanRatio) = q11EdgeS000G035082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082F03AtanH0 : Rat := ((8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G035082F03AtanH1 : Rat := ((2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G035082F03AtanH2 : Rat := ((1224327589253419533037372359943772773951172986174946988260410031233608242893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G035082F03AtanH3 : Rat := ((144676126019342973402959691821745060792305042047375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G035082F03AtanH4 : Rat := ((13296971874178017279237887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G035082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F03AtanP1 : Rat := ((134682398100404725561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G035082F03AtanP2 : Rat := ((18139348358075902428255859470979726764721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G035082F03AtanP3 : Rat := ((2443050936844301498799509052419004072131308190564578421733481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G035082F03AtanP4 : Rat := ((329035958855630937338708035776204846576074825025563842927668524049250677690207841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G035082F03AtanP5 : Rat := ((44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G035082F03AtanP6 : Rat := ((5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G035082F03AtanH6_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 6 0 = q11EdgeS000G035082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082F03AtanH5_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 5 1 = q11EdgeS000G035082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-134682398100404725561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH6)) = q11EdgeS000G035082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 5 0 q11EdgeS000G035082F03AtanH6 q11EdgeS000G035082F03AtanH5 q11EdgeS000G035082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_45e36ad0dbd608da : q11EdgeS000G035082F03AtanH4 = N3.frac (13296971874178017279237887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanH4_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 4 2 = q11EdgeS000G035082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH4 = N3.frac (13296971874178017279237887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45e36ad0dbd608da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-134682398100404725561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-134682398100404725561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH5) = N3.frac (-134682398100404725561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-134682398100404725561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296971874178017279237887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH5)) = N3.frac (13296971874178017279237887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296971874178017279237887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296971874178017279237887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH5)) = q11EdgeS000G035082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 4 1 q11EdgeS000G035082F03AtanH5 q11EdgeS000G035082F03AtanH4 q11EdgeS000G035082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cd377415ca1368e3 : q11EdgeS000G035082F03AtanH3 = N3.frac (144676126019342973402959691821745060792305042047375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanH3_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 3 3 = q11EdgeS000G035082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH3 = N3.frac (144676126019342973402959691821745060792305042047375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd377415ca1368e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH4 = N3.frac (13296971874178017279237887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_45e36ad0dbd608da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-134682398100404725561 : Int) * (13296971874178017279237887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1790868059487928457872373880994021947468529607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH4) = N3.frac (-1790868059487928457872373880994021947468529607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1790868059487928457872373880994021947468529607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676126019342973402959691821745060792305042047375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH4)) = N3.frac (144676126019342973402959691821745060792305042047375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676126019342973402959691821745060792305042047375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676126019342973402959691821745060792305042047375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH4)) = q11EdgeS000G035082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 3 2 q11EdgeS000G035082F03AtanH4 q11EdgeS000G035082F03AtanH3 q11EdgeS000G035082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0cca5bd5b2007bf3 : q11EdgeS000G035082F03AtanH2 = N3.frac (1224327589253419533037372359943772773951172986174946988260410031233608242893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanH2_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 2 4 = q11EdgeS000G035082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH2 = N3.frac (1224327589253419533037372359943772773951172986174946988260410031233608242893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0cca5bd5b2007bf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH3 = N3.frac (144676126019342973402959691821745060792305042047375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cd377415ca1368e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-134682398100404725561 : Int) * (144676126019342973402959691821745060792305042047375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-19485327600161472770561614213951503454670871971389943572613252435452375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH3) = N3.frac (-19485327600161472770561614213951503454670871971389943572613252435452375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-19485327600161472770561614213951503454670871971389943572613252435452375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224327589253419533037372359943772773951172986174946988260410031233608242893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH3)) = N3.frac (1224327589253419533037372359943772773951172986174946988260410031233608242893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224327589253419533037372359943772773951172986174946988260410031233608242893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224327589253419533037372359943772773951172986174946988260410031233608242893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH3)) = q11EdgeS000G035082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 2 3 q11EdgeS000G035082F03AtanH3 q11EdgeS000G035082F03AtanH2 q11EdgeS000G035082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1189bb9d827d636 : q11EdgeS000G035082F03AtanH1 = N3.frac (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanH1_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 1 5 = q11EdgeS000G035082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH1 = N3.frac (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1189bb9d827d636
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH2 = N3.frac (1224327589253419533037372359943772773951172986174946988260410031233608242893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0cca5bd5b2007bf3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134682398100404725561 : Int) * (1224327589253419533037372359943772773951172986174946988260410031233608242893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-164895375781137848005263854151560606919577327450373921192722270959807214332737571321459093687973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH2) = N3.frac (-164895375781137848005263854151560606919577327450373921192722270959807214332737571321459093687973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-164895375781137848005263854151560606919577327450373921192722270959807214332737571321459093687973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH2)) = N3.frac (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH2)) = q11EdgeS000G035082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 1 4 q11EdgeS000G035082F03AtanH2 q11EdgeS000G035082F03AtanH1 q11EdgeS000G035082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98b8bbb3850faa64 : q11EdgeS000G035082F03AtanH0 = N3.frac (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanH0_exact : hsum (-q11EdgeS000G035082F03AtanDown ^ 2) 0 6 = q11EdgeS000G035082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge8 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (-134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F03AtanH0 = N3.frac (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98b8bbb3850faa64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F03AtanH1 = N3.frac (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1189bb9d827d636
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-134682398100404725561 : Int) * (2466900131112870007318244806771681131759204145994483575367640334763703976062307097705199751318057307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-332248025532484171898681390326913084728807691374963916116477032692208402350309982831737057158112612721957177933005724227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH1) = N3.frac (-332248025532484171898681390326913084728807691374963916116477032692208402350309982831737057158112612721957177933005724227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-332248025532484171898681390326913084728807691374963916116477032692208402350309982831737057158112612721957177933005724227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH1)) = N3.frac (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F03AtanDown ^ 2)) * q11EdgeS000G035082F03AtanH1)) = q11EdgeS000G035082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F03AtanDown ^ 2) 0 5 q11EdgeS000G035082F03AtanH1 q11EdgeS000G035082F03AtanH0 q11EdgeS000G035082F03AtanH1_exact hBridge33
theorem q11EdgeS000G035082F03AtanP0_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e890d143c4c4ad1d : q11EdgeS000G035082F03AtanP1 = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP1_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP1 = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e890d143c4c4ad1d
  have hBridge2 : q11EdgeS000G035082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP0 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134682398100404725561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (134682398100404725561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP0 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 0 q11EdgeS000G035082F03AtanP0 q11EdgeS000G035082F03AtanP1 q11EdgeS000G035082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9311f1f497065e31 : q11EdgeS000G035082F03AtanP2 = N3.frac (18139348358075902428255859470979726764721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP2_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP2 = N3.frac (18139348358075902428255859470979726764721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9311f1f497065e31
  have hBridge2 : q11EdgeS000G035082F03AtanP1 = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e890d143c4c4ad1d
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134682398100404725561 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18139348358075902428255859470979726764721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP1 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (18139348358075902428255859470979726764721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18139348358075902428255859470979726764721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18139348358075902428255859470979726764721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP1 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 1 q11EdgeS000G035082F03AtanP1 q11EdgeS000G035082F03AtanP2 q11EdgeS000G035082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1d29eccb9059d1fd : q11EdgeS000G035082F03AtanP3 = N3.frac (2443050936844301498799509052419004072131308190564578421733481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP3_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP3 = N3.frac (2443050936844301498799509052419004072131308190564578421733481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d29eccb9059d1fd
  have hBridge2 : q11EdgeS000G035082F03AtanP2 = N3.frac (18139348358075902428255859470979726764721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9311f1f497065e31
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18139348358075902428255859470979726764721 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2443050936844301498799509052419004072131308190564578421733481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP2 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (2443050936844301498799509052419004072131308190564578421733481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2443050936844301498799509052419004072131308190564578421733481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2443050936844301498799509052419004072131308190564578421733481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP2 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 2 q11EdgeS000G035082F03AtanP2 q11EdgeS000G035082F03AtanP3 q11EdgeS000G035082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f47758192926b1a0 : q11EdgeS000G035082F03AtanP4 = N3.frac (329035958855630937338708035776204846576074825025563842927668524049250677690207841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP4_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP4 = N3.frac (329035958855630937338708035776204846576074825025563842927668524049250677690207841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f47758192926b1a0
  have hBridge2 : q11EdgeS000G035082F03AtanP3 = N3.frac (2443050936844301498799509052419004072131308190564578421733481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1d29eccb9059d1fd
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2443050936844301498799509052419004072131308190564578421733481 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (329035958855630937338708035776204846576074825025563842927668524049250677690207841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP3 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (329035958855630937338708035776204846576074825025563842927668524049250677690207841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329035958855630937338708035776204846576074825025563842927668524049250677690207841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (329035958855630937338708035776204846576074825025563842927668524049250677690207841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP3 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 3 q11EdgeS000G035082F03AtanP3 q11EdgeS000G035082F03AtanP4 q11EdgeS000G035082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a203691e5f98bd8 : q11EdgeS000G035082F03AtanP5 = N3.frac (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP5_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP5 = N3.frac (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a203691e5f98bd8
  have hBridge2 : q11EdgeS000G035082F03AtanP4 = N3.frac (329035958855630937338708035776204846576074825025563842927668524049250677690207841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f47758192926b1a0
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329035958855630937338708035776204846576074825025563842927668524049250677690207841 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP4 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP4 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 4 q11EdgeS000G035082F03AtanP4 q11EdgeS000G035082F03AtanP5 q11EdgeS000G035082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e21bab3f9bcb8569 : q11EdgeS000G035082F03AtanP6 = N3.frac (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanP6_exact : (q11EdgeS000G035082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G035082F03AtanP6 = N3.frac (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e21bab3f9bcb8569
  have hBridge2 : q11EdgeS000G035082F03AtanP5 = N3.frac (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a203691e5f98bd8
  have hBridge3 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11605274581 : Int) * (11605274581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (134682398100404725561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F03AtanDown ^ 2) = (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanDown) := pow_two q11EdgeS000G035082F03AtanDown
  have hBridge10 : (q11EdgeS000G035082F03AtanDown ^ 2) = N3.frac (134682398100404725561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44315351999942475592365048363203228110503064096462252982886569826510820305185235885461301652655323801 : Int) * (134682398100404725561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F03AtanP5 * (q11EdgeS000G035082F03AtanDown ^ 2)) = N3.frac (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F03AtanP5 * (q11EdgeS000G035082F03AtanDown ^ 2)) = q11EdgeS000G035082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F03AtanDown ^ 2) 5 q11EdgeS000G035082F03AtanP5 q11EdgeS000G035082F03AtanP6 q11EdgeS000G035082F03AtanP5_exact hBridge19
def q11EdgeS000G035082F03AtanSeries : QI := ⟨((1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Rat) / (45045 * 2 ^ 520)), ((1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G035082F03AtanShifted : QI := ⟨((1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Rat) / (45045 * 2 ^ 520)), ((1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G035082F03AtanPositive : QI := ⟨((4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G035082F03AtanValue : QI := ⟨((214437997817 : Rat) / 137438953472), ((857751991269 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_df019bd840216682 : q11EdgeS000G035082F03AtanSeries.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9cbadec113fb507 : q11EdgeS000G035082F03AtanSeries.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanSeries_exact : atser q11EdgeS000G035082F03AtanRatio = q11EdgeS000G035082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082F03AtanRatio q11EdgeS000G035082F03AtanDown q11EdgeS000G035082F03AtanUp q11EdgeS000G035082F03AtanH0 q11EdgeS000G035082F03AtanP6 q11EdgeS000G035082F03AtanSeries
    q11EdgeS000G035082F03AtanDown_exact q11EdgeS000G035082F03AtanUp_exact q11EdgeS000G035082F03AtanH0_exact q11EdgeS000G035082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03AtanDown = N3.frac (11605274581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G035082F03AtanUp = N3.frac (5802637291) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G035082F03AtanH0 = N3.frac (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98b8bbb3850faa64
  have hBridge7 : q11EdgeS000G035082F03AtanP6 = N3.frac (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e21bab3f9bcb8569
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11605274581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11605274581 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11605274581 : Int) * (8947163579545605778985861249600109231467701764461884508042118193380651801886004429408889412058519473312682533707637058823613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (103834290061749590277111319518377044078775564609598357424538884347038120813639495064272393149202770928129182473359916044339277711481153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) = N3.frac (103834290061749590277111319518377044078775564609598357424538884347038120813639495064272393149202770928129182473359916044339277711481153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11605274581 : Int) * (5968497880015819230529531954580539311099474028163580280472701127971400924672921698188691317129772899305848331164996377361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) = N3.frac (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat)) = N3.frac (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((103834290061749590277111319518377044078775564609598357424538884347038120813639495064272393149202770928129182473359916044339277711481153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) - ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat))) = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((103834290061749590277111319518377044078775564609598357424538884347038120813639495064272393149202770928129182473359916044339277711481153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (69266056733699974793955356362320779384373977101516476338922689064856527246066553922992573084341563306616834182310402575144697160741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631863404821048984071839308456477799706013517306124187006009077913026891436167092157397852833441770882732781603340499431187643452737949627396780984202639079629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) + ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat))) = N3.frac (1631863404821048984071839308456477799706013517306124187006009077913026891436167092157397852833441770882732781603340499431187643452737949627396780984202639079629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5802637291 : Int) * 1099511627776 - (11605274581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G035082F03AtanUp - q11EdgeS000G035082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1631863404821048984071839308456477799706013517306124187006009077913026891436167092157397852833441770882732781603340499431187643452737949627396780984202639079629 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) + ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F03AtanUp - q11EdgeS000G035082F03AtanDown)) = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082F03AtanSeries.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df019bd840216682
  have hBridge52 : q11EdgeS000G035082F03AtanSeries.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9cbadec113fb507
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) - ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat))) = q11EdgeS000G035082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanH0) + ((q11EdgeS000G035082F03AtanDown * q11EdgeS000G035082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F03AtanUp - q11EdgeS000G035082F03AtanDown)) = q11EdgeS000G035082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1da51eb07c3a4184 : q11EdgeS000G035082F03AtanShifted.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1a15f6025ed4b52 : q11EdgeS000G035082F03AtanShifted.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanShifted_exact : atanS q11EdgeS000G035082F03AtanReduced = q11EdgeS000G035082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082F03AtanReduced q11EdgeS000G035082F03AtanRatio q11EdgeS000G035082F03AtanIndex q11EdgeS000G035082F03AtanSeries q11EdgeS000G035082F03AtanShifted
    q11EdgeS000G035082F03AtanIndex_exact q11EdgeS000G035082F03AtanRatio_exact q11EdgeS000G035082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03AtanSeries.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df019bd840216682
  have hBridge5 : q11EdgeS000G035082F03AtanSeries.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9cbadec113fb507
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082F03AtanSeries.lo) = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082F03AtanSeries.hi) = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082F03AtanShifted.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da51eb07c3a4184
  have hBridge17 : q11EdgeS000G035082F03AtanShifted.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1a15f6025ed4b52
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082F03AtanSeries.lo) = q11EdgeS000G035082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082F03AtanSeries.hi) = q11EdgeS000G035082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c734a6e5db0266aa : q11EdgeS000G035082F03AtanPositive.lo = N3.frac (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3193558e531039e3 : q11EdgeS000G035082F03AtanPositive.hi = N3.frac (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G035082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F03AtanPositive_exact : atanP q11EdgeS000G035082F03AtanMagnitude = q11EdgeS000G035082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082F03AtanMagnitude q11EdgeS000G035082F03AtanReduced q11EdgeS000G035082F03AtanShifted q11EdgeS000G035082F03AtanPositive
    q11EdgeS000G035082F03AtanReduced_exact q11EdgeS000G035082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03AtanMagnitude = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (295444233904187443629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292325838999187443628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082F03AtanShifted.lo = N3.frac (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1da51eb07c3a4184
  have hBridge24 : q11EdgeS000G035082F03AtanShifted.hi = N3.frac (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1a15f6025ed4b52
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1631863404961668147520823178519061846922046693548569790342352703403477616682491962132534195191760959295227777444234903543551404781063403691870321795824480057549 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F03AtanShifted.hi) = N3.frac (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1631863404821048984071838828442704635165188195195504596123007944201365577926986063423162633377707955641514095264809024944153928598077066216306935231451315144499 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F03AtanShifted.lo) = N3.frac (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082F03AtanPositive.lo = N3.frac (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c734a6e5db0266aa
  have hBridge46 : q11EdgeS000G035082F03AtanPositive.hi = N3.frac (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3193558e531039e3
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F03AtanShifted.hi) = q11EdgeS000G035082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F03AtanShifted.lo) = q11EdgeS000G035082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082F03AtanValue_exact : atanI q11EdgeS000G035082F03AtanArgument = q11EdgeS000G035082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082F03AtanArgument q11EdgeS000G035082F03AtanMagnitude q11EdgeS000G035082F03AtanPositive q11EdgeS000G035082F03AtanValue
    q11EdgeS000G035082F03AtanMagnitude_exact q11EdgeS000G035082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03AtanArgument = N3.frac (295444233904187443629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (295444233904187443629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295444233904187443629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F03AtanPositive.lo = N3.frac (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c734a6e5db0266aa
  have hBridge10 : q11EdgeS000G035082F03AtanPositive.hi = N3.frac (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3193558e531039e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715503982536 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1000710311743969631526532541176827276174561290851383951225790534202553761839472270572014559918338091975276006894244346684288815795256435824470052869388253120112748749737951232 rfl
  have hInt13 : (4601149271348195498293162009063850759063917593564343804040814203383010567359567360662931093348728367527574703550930274194706987257346668492205088162739886410607136381731936807 : Int) * 1099511627776 < ((1715503982536 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1948287286909664579168350056695156800057411528428813117619706659315253175341499035922323466258068963201957806836274521287915010626931714777273617635880585279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G035082F03AtanPositive.lo) = N3.frac (1715503982536) 1099511627776 := root129_rdn_cert (1715503982536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715503982538 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1000710327956265448160839221904092901621066480068900422395356782728496671024078765800099070407555613341496687554016631992062523134588665382788756160756836025878453218101428223 rfl
  have hInt17 : (4601149271350877595999423574779217418195640192633741131233103537526448906958622458529121117601704242348729592270744840419220580111838083050639932874768223039795549863652812249 : Int) * 1099511627776 ≤ (1715503982538 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1948287270697368762534043375967891174610906339211296646450140410789310266156892540694238955768851441835737126176502235980141303287599485218954914344512002374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G035082F03AtanPositive.hi) = N3.frac (1715503982538) 1099511627776 := root129_rup_cert (1715503982538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082F03AtanValue.lo = N3.frac (214437997817) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G035082F03AtanValue.hi = N3.frac (857751991269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715503982536 : Int) * 137438953472 = (214437997817 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082F03AtanPositive.lo) = q11EdgeS000G035082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715503982538 : Int) * 549755813888 = (857751991269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082F03AtanPositive.hi) = q11EdgeS000G035082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082F03 : EV := ⟨⟨((642909550863 : Rat) / 137438953472), ((5143276406911 : Rat) / 1099511627776)⟩, ⟨((1952481227593 : Rat) / 1099511627776), ((976240613797 : Rat) / 549755813888)⟩, ⟨((214437997817 : Rat) / 137438953472), ((857751991269 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G035082F03AtU_exact : edge q11EdgeS000G035082F03U q11EdgeS000G035082Y = q11EdgeS000G035082F03 := by
  refine q11Edge082_exact q11EdgeS000G035082F03U q11EdgeS000G035082Y q11EdgeS000G035082F03LogArgument q11EdgeS000G035082F03AtanArgument q11EdgeS000G035082F03LogValue q11EdgeS000G035082F03AtanValue q11EdgeS000G035082F03
    q11EdgeS000G035082F03LogArgument_exact q11EdgeS000G035082F03AtanArgument_exact q11EdgeS000G035082F03LogValue_exact q11EdgeS000G035082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F03U = N3.frac (295444233904187443629) (50037086961665605000) := rfl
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
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (295444233904187443629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295444233904187443629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082F03LogValue.lo = N3.frac (1952481227593) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G035082F03LogValue.hi = N3.frac (976240613797) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1952481227593 : Int) * (1099511627776 : Int) = (1952481227593 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) = N3.frac (1952481227593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (976240613797 : Int) * (549755813888 : Int) = (976240613797 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) = N3.frac (976240613797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082F03AtanValue.lo = N3.frac (214437997817) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G035082F03AtanValue.hi = N3.frac (857751991269) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1952481227593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852969599817 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) - (1 : Rat)) = N3.frac (852969599817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (295444233904187443629 : Int) * (852969599817 : Int) * (55016358934390215465741844480000 : Int) = (252004949961494907312784376215893 : Int) * 50037086961665605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) - (1 : Rat))) = N3.frac (252004949961494907312784376215893) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (214437997817 : Int) * (21490765208746177916305408 : Int) = (2089694874471668507453125 : Int) * 10007417392333121 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.lo) = N3.frac (2089694874471668507453125) (21490765208746177916305408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21490765208746177916305408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55016358934390215465741844480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((252004949961494907312784376215893 : Int) * 21490765208746177916305408 + (2089694874471668507453125 : Int) * 55016358934390215465741844480000) * (55016358934390215465741844480000 : Int) = (257354568840142378691864376215893 : Int) * 55016358934390215465741844480000 * 21490765208746177916305408 := rfl
  have hBridge57 : ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.lo)) = N3.frac (257354568840142378691864376215893) (55016358934390215465741844480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((976240613797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426484799909 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) - (1 : Rat)) = N3.frac (426484799909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (295444233904187443629 : Int) * (426484799909 : Int) * (27508179467195107732870922240000 : Int) = (126002474980895175773344281829761 : Int) * 50037086961665605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) - (1 : Rat))) = N3.frac (126002474980895175773344281829761) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (857751991269 : Int) * (85963060834984711665221632 : Int) = (8358779497896419013890625 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.hi) = N3.frac (8358779497896419013890625) (85963060834984711665221632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85963060834984711665221632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27508179467195107732870922240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((126002474980895175773344281829761 : Int) * 85963060834984711665221632 + (8358779497896419013890625 : Int) * 27508179467195107732870922240000) * (27508179467195107732870922240000 : Int) = (128677284420222029857789281829761 : Int) * 27508179467195107732870922240000 * 85963060834984711665221632 := rfl
  have hBridge77 : ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.hi)) = N3.frac (128677284420222029857789281829761) (27508179467195107732870922240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55016358934390215465741844480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5143276406904 : Int) * 55016358934390215465741844480000 ≤ (257354568840142378691864376215893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4309448197333039427405341523968 rfl
  have hInt80 : (257354568840142378691864376215893 : Int) * 1099511627776 < ((5143276406904 : Int)+1) * 55016358934390215465741844480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50706910737057176038336502956031 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.lo))) = N3.frac (5143276406904) 1099511627776 := root129_rdn_cert (5143276406904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27508179467195107732870922240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5143276406911 : Int)-1) * 27508179467195107732870922240000 < (128677284420222029857789281829761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956544022054020081328152641535 rfl
  have hInt84 : (128677284420222029857789281829761 : Int) * 1099511627776 ≤ (5143276406911 : Int) * 27508179467195107732870922240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24551635445141087651542769598464 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.hi))) = N3.frac (5143276406911) 1099511627776 := root129_rup_cert (5143276406911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082F03.g.lo = N3.frac (642909550863) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5143276406904 : Int) * 137438953472 = (642909550863 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.lo))) = q11EdgeS000G035082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082F03.g.hi = N3.frac (5143276406911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5143276406911 : Int) * 1099511627776 = (5143276406911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F03AtanValue.hi))) = q11EdgeS000G035082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082F03.l.lo = N3.frac (1952481227593) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1952481227593 : Int) * 1099511627776 = (1952481227593 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.lo) = q11EdgeS000G035082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082F03.l.hi = N3.frac (976240613797) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (976240613797 : Int) * 549755813888 = (976240613797 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F03LogValue.hi) = q11EdgeS000G035082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082F03.a.lo = N3.frac (214437997817) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214437997817 : Int) * 137438953472 = (214437997817 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G035082F03AtanValue.lo = q11EdgeS000G035082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082F03.a.hi = N3.frac (857751991269) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857751991269 : Int) * 549755813888 = (857751991269 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G035082F03AtanValue.hi = q11EdgeS000G035082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082F03_exact : edge (q11EdgeS000G035082X + frequencyEdge 3) q11EdgeS000G035082Y = q11EdgeS000G035082F03 := by
  rw [q11EdgeS000G035082F03U_exact]
  exact q11EdgeS000G035082F03AtU_exact

end Li2Lean.P0.Q11Data
end
