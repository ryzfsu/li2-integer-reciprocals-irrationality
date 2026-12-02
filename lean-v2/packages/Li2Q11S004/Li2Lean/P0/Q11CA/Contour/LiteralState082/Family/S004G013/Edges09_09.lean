/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G013.Coordinates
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
def q11EdgeS004G013082F00U : Rat := ((14734892842108559019549 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082F00LogArgument : Rat := ((232325619860038605385788481397241440164163401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082F00AtanArgument : Rat := ((14734892842108559019549 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082F00U_exact : q11EdgeS004G013082X + frequencyEdge 0 = q11EdgeS004G013082F00U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 2 + (1 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (14734892842108559019549 : Int) * 5580025277611661005000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G013082X + frequencyEdge 0) = N3.frac (14734892842108559019549) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082F00U = N3.frac (14734892842108559019549) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14734892842108559019549 : Int) * 5580025277611661005000 = (14734892842108559019549 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X + frequencyEdge 0) = q11EdgeS004G013082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082F00LogArgument_exact : q11EdgeS004G013082F00U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082F00LogArgument := by
  have hBridge1 : q11EdgeS004G013082F00U = N3.frac (14734892842108559019549) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14734892842108559019549 : Int) * (14734892842108559019549 : Int) * (31136682098785094467084575955037610025000000 : Int) = (217117067068422048004185981397241440164163401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082F00U * q11EdgeS004G013082F00U) = N3.frac (217117067068422048004185981397241440164163401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00U ^ 2) = (q11EdgeS004G013082F00U * q11EdgeS004G013082F00U) := pow_two q11EdgeS004G013082F00U
  have hBridge8 : (q11EdgeS004G013082F00U ^ 2) = N3.frac (217117067068422048004185981397241440164163401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt10 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (779962891210000000 : Int) * (779962891210000000 : Int) * (1245467283951403778683383038201504401 : Int) = (608342111664662295264100000000000000 : Int) * 1116005055522332201 * 1116005055522332201 := rfl
  have hBridge14 : (q11EdgeS004G013082Y * q11EdgeS004G013082Y) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G013082Y ^ 2) = (q11EdgeS004G013082Y * q11EdgeS004G013082Y) := pow_two q11EdgeS004G013082Y
  have hBridge16 : (q11EdgeS004G013082Y ^ 2) = N3.frac (608342111664662295264100000000000000) (1245467283951403778683383038201504401) := hBridge15.trans hBridge14
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1245467283951403778683383038201504401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((217117067068422048004185981397241440164163401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082F00U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082F00LogArgument = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 = (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082F00U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082F00AtanArgument_exact : q11EdgeS004G013082F00U / q11EdgeS004G013082Y = q11EdgeS004G013082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G013082F00U = N3.frac (14734892842108559019549) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14734892842108559019549 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (14734892842108559019549 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082F00U / q11EdgeS004G013082Y) = N3.frac (14734892842108559019549) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082F00AtanArgument = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14734892842108559019549 : Int) * 3899814456050000000000 = (14734892842108559019549 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082F00U / q11EdgeS004G013082Y) = q11EdgeS004G013082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082F00LogK : Int := 3
def q11EdgeS004G013082F00LogDown : Rat := ((1025497513093 : Rat) / 1099511627776)
def q11EdgeS004G013082F00LogUp : Rat := ((512748756547 : Rat) / 549755813888)
def q11EdgeS004G013082F00LogY : Rat := ((-74014114683 : Rat) / 2125009140869)
theorem q11EdgeS004G013082F00LogK_exact : logRed q11EdgeS004G013082F00LogArgument = q11EdgeS004G013082F00LogK := by
  have hBridge1 : q11EdgeS004G013082F00LogArgument = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1052091435091293357930266248212376356396601 : Int) * 232325619860038605385788481397241440164163401 + (-7850155454314109426632801542249604640073765 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082F00LogArgument.num = (232325619860038605385788481397241440164163401 : Int) ∧ q11EdgeS004G013082F00LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (1052091435091293357930266248212376356396601) (-7850155454314109426632801542249604640073765) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 232325619860038605385788481397241440164163401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232325619860038605385788481397241440164163401 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232325619860038605385788481397241440164163401 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (249093456790280755736676607640300880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232325619860038605385788481397241440164163401 : Int) * 1 * (249093456790280755736676607640300880200000000 : Int) = (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082F00LogArgument / pow2z (3 : Int)) = N3.frac (232325619860038605385788481397241440164163401) (249093456790280755736676607640300880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (249093456790280755736676607640300880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249093456790280755736676607640300880199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (232325619860038605385788481397241440164163401 : Int) * 3 ≤ (4 : Int) * 249093456790280755736676607640300880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299396967581007206789340986369479200307509797 rfl
  have hBridge42 : (q11EdgeS004G013082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (249093456790280755736676607640300880200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249093456790280755736676607640300880199999999 rfl
  have hInt45 : (2 : Int) * 249093456790280755736676607640300880200000000 ≤ (232325619860038605385788481397241440164163401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198789945999554304684012228911122560092490203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G013082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232325619860038605385788481397241440164163401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G013082F00LogDown_exact : rdn (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK) = q11EdgeS004G013082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogArgument = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249093456790280755736676607640300880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232325619860038605385788481397241440164163401 : Int) * 1 * (249093456790280755736676607640300880200000000 : Int) = (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK) = N3.frac (232325619860038605385788481397241440164163401) (249093456790280755736676607640300880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (249093456790280755736676607640300880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1025497513093 : Int) * 249093456790280755736676607640300880200000000 ≤ (232325619860038605385788481397241440164163401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207671240710759334395755023622881236154226176 rfl
  have hInt18 : (232325619860038605385788481397241440164163401 : Int) * 1099511627776 < ((1025497513093 : Int)+1) * 249093456790280755736676607640300880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41422216079521421340921584017419644045773823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK)) = N3.frac (1025497513093) 1099511627776 := root129_rdn_cert (1025497513093 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F00LogDown = N3.frac (1025497513093) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025497513093 : Int) * 1099511627776 = (1025497513093 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK)) = q11EdgeS004G013082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F00LogUp_exact : rup (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK) = q11EdgeS004G013082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G013082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G013082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogArgument = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (249093456790280755736676607640300880200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232325619860038605385788481397241440164163401 : Int) * 1 * (249093456790280755736676607640300880200000000 : Int) = (232325619860038605385788481397241440164163401 : Int) * 31136682098785094467084575955037610025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK) = N3.frac (232325619860038605385788481397241440164163401) (249093456790280755736676607640300880200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (249093456790280755736676607640300880200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1025497513094 : Int)-1) * 249093456790280755736676607640300880200000000 < (232325619860038605385788481397241440164163401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 207671240710759334395755023622881236154226175 rfl
  have hInt18 : (232325619860038605385788481397241440164163401 : Int) * 1099511627776 ≤ (1025497513094 : Int) * 249093456790280755736676607640300880200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41422216079521421340921584017419644045773824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK)) = N3.frac (1025497513094) 1099511627776 := root129_rup_cert (1025497513094 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082F00LogUp = N3.frac (512748756547) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025497513094 : Int) * 549755813888 = (512748756547 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082F00LogArgument / pow2z q11EdgeS004G013082F00LogK)) = q11EdgeS004G013082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082F00LogY_exact : logCoordinate q11EdgeS004G013082F00LogDown = q11EdgeS004G013082F00LogY := by
  have hBridge1 : q11EdgeS004G013082F00LogDown = N3.frac (1025497513093) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1025497513093 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-74014114683 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082F00LogDown - (1 : Rat)) = N3.frac (-74014114683) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1025497513093 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2125009140869 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082F00LogDown + (1 : Rat)) = N3.frac (2125009140869) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-74014114683 : Int) * 1099511627776 * (2125009140869 : Int) = (-74014114683 : Int) * 1099511627776 * (2125009140869 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082F00LogDown - (1 : Rat)) / (q11EdgeS004G013082F00LogDown + (1 : Rat))) = N3.frac (-74014114683) (2125009140869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082F00LogDown = ((q11EdgeS004G013082F00LogDown - (1 : Rat)) / (q11EdgeS004G013082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082F00LogDown = N3.frac (-74014114683) (2125009140869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt23 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-74014114683 : Int) * 2125009140869 = (-74014114683 : Int) * 2125009140869 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082F00LogDown = q11EdgeS004G013082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082F00LogH0 : Rat := ((723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092 : Rat) / 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385)
def q11EdgeS004G013082F00LogH1 : Rat := ((160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489 : Rat) / 480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355)
def q11EdgeS004G013082F00LogH2 : Rat := ((7096301485634473289769719210787418288557864527314973715965528964526468073312 : Rat) / 35450759561352705584222891235931389607217659940238797514102098397628818338185)
def q11EdgeS004G013082F00LogH3 : Rat := ((224515270580780146655659945886588032542958869734215 : Rat) / 1570123939626530904415705339291975282570954870545917)
def q11EdgeS004G013082F00LogH4 : Rat := ((49721605139095634832541172 : Rat) / 447050721028903743121440939)
def q11EdgeS004G013082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F00LogP1 : Rat := ((5478089172308276190489 : Rat) / 4515663848776805486075161)
def q11EdgeS004G013082F00LogP2 : Rat := ((30009460979761174506301434779838410214059121 : Rat) / 20391219995149752005398770640155523150272141175921)
def q11EdgeS004G013082F00LogP3 : Rat := ((164394503260037403518441404041327950542374948441726024851303900169 : Rat) / 92079894964552482036942574638782830148617298546074798737927528305529398281)
def q11EdgeS004G013082F00LogP4 : Rat := ((900567748295808511731704379903591687463764761932598760200813891350177179096527283292641 : Rat) / 415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241)
def q11EdgeS004G013082F00LogP5 : Rat := ((4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449 : Rat) / 1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801)
def q11EdgeS004G013082F00LogP6 : Rat := ((27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561 : Rat) / 8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961)
theorem q11EdgeS004G013082F00LogH6_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 6 0 = q11EdgeS004G013082F00LogH6 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082F00LogH5_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 5 1 = q11EdgeS004G013082F00LogH5 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4515663848776805486075161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH6)) = q11EdgeS004G013082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 5 0 q11EdgeS004G013082F00LogH6 q11EdgeS004G013082F00LogH5 q11EdgeS004G013082F00LogH6_exact hBridge32
theorem q11EdgeS004G013082F00LogH4_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 4 2 = q11EdgeS004G013082F00LogH4 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH4 = N3.frac (49721605139095634832541172) (447050721028903743121440939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49672302336544860346826771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (1 : Int) * (49672302336544860346826771 : Int) = (5478089172308276190489 : Int) * 4515663848776805486075161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH5) = N3.frac (5478089172308276190489) (49672302336544860346826771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49672302336544860346826771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (447050721028903743121440939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49672302336544860346826771 + (5478089172308276190489 : Int) * 9) * (447050721028903743121440939 : Int) = (49721605139095634832541172 : Int) * 9 * 49672302336544860346826771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH5)) = N3.frac (49721605139095634832541172) (447050721028903743121440939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (447050721028903743121440939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (447050721028903743121440939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49721605139095634832541172 : Int) * 447050721028903743121440939 = (49721605139095634832541172 : Int) * 447050721028903743121440939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH5)) = q11EdgeS004G013082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 4 1 q11EdgeS004G013082F00LogH5 q11EdgeS004G013082F00LogH4 q11EdgeS004G013082F00LogH5_exact hBridge32
theorem q11EdgeS004G013082F00LogH3_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 3 3 = q11EdgeS004G013082F00LogH3 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH3 = N3.frac (224515270580780146655659945886588032542958869734215) (1570123939626530904415705339291975282570954870545917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH4 = N3.frac (49721605139095634832541172) (447050721028903743121440939) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (447050721028903743121440939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224303419946647272059386477041710754652993552935131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (49721605139095634832541172 : Int) * (224303419946647272059386477041710754652993552935131 : Int) = (30264376304696370896209834982468269995045257012 : Int) * 4515663848776805486075161 * 447050721028903743121440939 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH4) = N3.frac (30264376304696370896209834982468269995045257012) (224303419946647272059386477041710754652993552935131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224303419946647272059386477041710754652993552935131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1570123939626530904415705339291975282570954870545917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224303419946647272059386477041710754652993552935131 + (30264376304696370896209834982468269995045257012 : Int) * 7) * (1570123939626530904415705339291975282570954870545917 : Int) = (224515270580780146655659945886588032542958869734215 : Int) * 7 * 224303419946647272059386477041710754652993552935131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH4)) = N3.frac (224515270580780146655659945886588032542958869734215) (1570123939626530904415705339291975282570954870545917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1570123939626530904415705339291975282570954870545917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1570123939626530904415705339291975282570954870545917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224515270580780146655659945886588032542958869734215 : Int) * 1570123939626530904415705339291975282570954870545917 = (224515270580780146655659945886588032542958869734215 : Int) * 1570123939626530904415705339291975282570954870545917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH4)) = q11EdgeS004G013082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 3 2 q11EdgeS004G013082F00LogH4 q11EdgeS004G013082F00LogH3 q11EdgeS004G013082F00LogH4_exact hBridge32
theorem q11EdgeS004G013082F00LogH2_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 2 4 = q11EdgeS004G013082F00LogH2 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH2 = N3.frac (7096301485634473289769719210787418288557864527314973715965528964526468073312) (35450759561352705584222891235931389607217659940238797514102098397628818338185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH3 = N3.frac (224515270580780146655659945886588032542958869734215) (1570123939626530904415705339291975282570954870545917) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1570123939626530904415705339291975282570954870545917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7090151912270541116844578247186277921443531988047759502820419679525763667637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (224515270580780146655659945886588032542958869734215 : Int) * (7090151912270541116844578247186277921443531988047759502820419679525763667637 : Int) = (1229914672786434585028192720228073422866507853442842629021857000140881135 : Int) * 4515663848776805486075161 * 1570123939626530904415705339291975282570954870545917 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH3) = N3.frac (1229914672786434585028192720228073422866507853442842629021857000140881135) (7090151912270541116844578247186277921443531988047759502820419679525763667637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7090151912270541116844578247186277921443531988047759502820419679525763667637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35450759561352705584222891235931389607217659940238797514102098397628818338185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7090151912270541116844578247186277921443531988047759502820419679525763667637 + (1229914672786434585028192720228073422866507853442842629021857000140881135 : Int) * 5) * (35450759561352705584222891235931389607217659940238797514102098397628818338185 : Int) = (7096301485634473289769719210787418288557864527314973715965528964526468073312 : Int) * 5 * 7090151912270541116844578247186277921443531988047759502820419679525763667637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH3)) = N3.frac (7096301485634473289769719210787418288557864527314973715965528964526468073312) (35450759561352705584222891235931389607217659940238797514102098397628818338185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35450759561352705584222891235931389607217659940238797514102098397628818338185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35450759561352705584222891235931389607217659940238797514102098397628818338185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7096301485634473289769719210787418288557864527314973715965528964526468073312 : Int) * 35450759561352705584222891235931389607217659940238797514102098397628818338185 = (7096301485634473289769719210787418288557864527314973715965528964526468073312 : Int) * 35450759561352705584222891235931389607217659940238797514102098397628818338185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH3)) = q11EdgeS004G013082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 2 3 q11EdgeS004G013082F00LogH3 q11EdgeS004G013082F00LogH2 q11EdgeS004G013082F00LogH3_exact hBridge32
theorem q11EdgeS004G013082F00LogH1_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 1 5 = q11EdgeS004G013082F00LogH1 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH1 = N3.frac (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489) (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH2 = N3.frac (7096301485634473289769719210787418288557864527314973715965528964526468073312) (35450759561352705584222891235931389607217659940238797514102098397628818338185) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35450759561352705584222891235931389607217659940238797514102098397628818338185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (7096301485634473289769719210787418288557864527314973715965528964526468073312 : Int) * (160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785 : Int) = (38874172331889342467163543766997174174752354066535042361016974526789834447440177773114706929129568 : Int) * 4515663848776805486075161 * 35450759561352705584222891235931389607217659940238797514102098397628818338185 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH2) = N3.frac (38874172331889342467163543766997174174752354066535042361016974526789834447440177773114706929129568) (160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785 + (38874172331889342467163543766997174174752354066535042361016974526789834447440177773114706929129568 : Int) * 3) * (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 : Int) = (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489 : Int) * 3 * 160083713362879095096453278946289422320984307353968081033351132512877144552048745730343690898026322785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH2)) = N3.frac (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489) (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489 : Int) * 480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 = (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489 : Int) * 480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH2)) = q11EdgeS004G013082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 1 4 q11EdgeS004G013082F00LogH2 q11EdgeS004G013082F00LogH1 q11EdgeS004G013082F00LogH2_exact hBridge32
theorem q11EdgeS004G013082F00LogH0_exact : hsum (q11EdgeS004G013082F00LogY ^ 2) 0 6 = q11EdgeS004G013082F00LogH0 := by
  have hBridge1 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt2 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge6 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge8 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082F00LogH0 = N3.frac (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092) (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082F00LogH1 = N3.frac (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489) (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355) := rfl
  have hInt19 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5478089172308276190489 : Int) * (160200335879874763123854769577590413843508564416167686160434183436457514055391066263663035018813711489 : Int) * (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) = (292530575127896993948319920673928755191131877900371497377276730597360011710960051184934033478035338825130196843262683942707 : Int) * 4515663848776805486075161 * 480251140088637285289359836838868266962952922061904243100053397538631433656146237191031072694078968355 := rfl
  have hBridge23 : ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH1) = N3.frac (292530575127896993948319920673928755191131877900371497377276730597360011710960051184934033478035338825130196843262683942707) (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 + (292530575127896993948319920673928755191131877900371497377276730597360011710960051184934033478035338825130196843262683942707 : Int) * 1) * (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) = (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092 : Int) * 1 * 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH1)) = N3.frac (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092) (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092 : Int) * 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 = (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092 : Int) * 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082F00LogY ^ 2) * q11EdgeS004G013082F00LogH1)) = q11EdgeS004G013082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 0 5 q11EdgeS004G013082F00LogH1 q11EdgeS004G013082F00LogH0 q11EdgeS004G013082F00LogH1_exact hBridge32
theorem q11EdgeS004G013082F00LogP0_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F00LogP0 := by
  have hBridge1 : q11EdgeS004G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082F00LogP1_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F00LogP1 := by
  have hBridge1 : q11EdgeS004G013082F00LogP1 = N3.frac (5478089172308276190489) (4515663848776805486075161) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5478089172308276190489 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 1 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP0 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5478089172308276190489 : Int) * 4515663848776805486075161 = (5478089172308276190489 : Int) * 4515663848776805486075161 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP0 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 0 q11EdgeS004G013082F00LogP0 q11EdgeS004G013082F00LogP1 q11EdgeS004G013082F00LogP0_exact hBridge19
theorem q11EdgeS004G013082F00LogP2_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F00LogP2 := by
  have hBridge1 : q11EdgeS004G013082F00LogP2 = N3.frac (30009460979761174506301434779838410214059121) (20391219995149752005398770640155523150272141175921) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP1 = N3.frac (5478089172308276190489) (4515663848776805486075161) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20391219995149752005398770640155523150272141175921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5478089172308276190489 : Int) * (5478089172308276190489 : Int) * (20391219995149752005398770640155523150272141175921 : Int) = (30009460979761174506301434779838410214059121 : Int) * 4515663848776805486075161 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP1 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (30009460979761174506301434779838410214059121) (20391219995149752005398770640155523150272141175921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20391219995149752005398770640155523150272141175921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20391219995149752005398770640155523150272141175921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30009460979761174506301434779838410214059121 : Int) * 20391219995149752005398770640155523150272141175921 = (30009460979761174506301434779838410214059121 : Int) * 20391219995149752005398770640155523150272141175921 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP1 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 1 q11EdgeS004G013082F00LogP1 q11EdgeS004G013082F00LogP2 q11EdgeS004G013082F00LogP1_exact hBridge19
theorem q11EdgeS004G013082F00LogP3_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F00LogP3 := by
  have hBridge1 : q11EdgeS004G013082F00LogP3 = N3.frac (164394503260037403518441404041327950542374948441726024851303900169) (92079894964552482036942574638782830148617298546074798737927528305529398281) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP2 = N3.frac (30009460979761174506301434779838410214059121) (20391219995149752005398770640155523150272141175921) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (20391219995149752005398770640155523150272141175921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92079894964552482036942574638782830148617298546074798737927528305529398281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30009460979761174506301434779838410214059121 : Int) * (5478089172308276190489 : Int) * (92079894964552482036942574638782830148617298546074798737927528305529398281 : Int) = (164394503260037403518441404041327950542374948441726024851303900169 : Int) * 20391219995149752005398770640155523150272141175921 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP2 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (164394503260037403518441404041327950542374948441726024851303900169) (92079894964552482036942574638782830148617298546074798737927528305529398281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92079894964552482036942574638782830148617298546074798737927528305529398281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92079894964552482036942574638782830148617298546074798737927528305529398281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164394503260037403518441404041327950542374948441726024851303900169 : Int) * 92079894964552482036942574638782830148617298546074798737927528305529398281 = (164394503260037403518441404041327950542374948441726024851303900169 : Int) * 92079894964552482036942574638782830148617298546074798737927528305529398281 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP2 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 2 q11EdgeS004G013082F00LogP2 q11EdgeS004G013082F00LogP3 q11EdgeS004G013082F00LogP2_exact hBridge19
theorem q11EdgeS004G013082F00LogP4_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F00LogP4 := by
  have hBridge1 : q11EdgeS004G013082F00LogP4 = N3.frac (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641) (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP3 = N3.frac (164394503260037403518441404041327950542374948441726024851303900169) (92079894964552482036942574638782830148617298546074798737927528305529398281) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (92079894964552482036942574638782830148617298546074798737927528305529398281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164394503260037403518441404041327950542374948441726024851303900169 : Int) * (5478089172308276190489 : Int) * (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 : Int) = (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641 : Int) * 92079894964552482036942574638782830148617298546074798737927528305529398281 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP3 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641) (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641 : Int) * 415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 = (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641 : Int) * 415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP3 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 3 q11EdgeS004G013082F00LogP3 q11EdgeS004G013082F00LogP4 q11EdgeS004G013082F00LogP3_exact hBridge19
theorem q11EdgeS004G013082F00LogP5_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F00LogP5 := by
  have hBridge1 : q11EdgeS004G013082F00LogP5 = N3.frac (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449) (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP4 = N3.frac (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641) (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (900567748295808511731704379903591687463764761932598760200813891350177179096527283292641 : Int) * (5478089172308276190489 : Int) * (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 : Int) = (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449 : Int) * 415801852890595052198579945315037460573985213906410600086626318215265310524801936961931664670198241 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP4 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449) (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449 : Int) * 1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 = (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449 : Int) * 1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP4 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 4 q11EdgeS004G013082F00LogP4 q11EdgeS004G013082F00LogP5 q11EdgeS004G013082F00LogP4_exact hBridge19
theorem q11EdgeS004G013082F00LogP6_exact : (q11EdgeS004G013082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F00LogP6 := by
  have hBridge1 : q11EdgeS004G013082F00LogP6 = N3.frac (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561) (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961) := rfl
  have hBridge2 : q11EdgeS004G013082F00LogP5 = N3.frac (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449) (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801) := rfl
  have hBridge3 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hInt4 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge8 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge10 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge9.trans hBridge8
  have hInt11 : (1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4933390430869313655824773202537710517684253139197983561111322674971061400152895422875054883085959864047891449 : Int) * (5478089172308276190489 : Int) * (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 : Int) = (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561 : Int) * 1877621395352471536866431653414354909128268924662929155874748680828280570800052756963907010097482368533809488164626895991801 * 4515663848776805486075161 := rfl
  have hBridge15 : (q11EdgeS004G013082F00LogP5 * (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561) (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561 : Int) * 8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 = (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561 : Int) * 8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 := rfl
  have hBridge19 : (q11EdgeS004G013082F00LogP5 * (q11EdgeS004G013082F00LogY ^ 2)) = q11EdgeS004G013082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00LogY ^ 2) 5 q11EdgeS004G013082F00LogP5 q11EdgeS004G013082F00LogP6 q11EdgeS004G013082F00LogP5_exact hBridge19
def q11EdgeS004G013082F00LogPositive : QI := ⟨((552436782961 : Rat) / 274877906944), ((1104873565923 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082F00LogPositive_exact : logPos q11EdgeS004G013082F00LogArgument q11EdgeS004G013082F00LogK = q11EdgeS004G013082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082F00LogArgument q11EdgeS004G013082F00LogK q11EdgeS004G013082F00LogDown q11EdgeS004G013082F00LogUp q11EdgeS004G013082F00LogY q11EdgeS004G013082F00LogH0 q11EdgeS004G013082F00LogP6 q11EdgeS004G013082F00LogPositive
    q11EdgeS004G013082F00LogDown_exact q11EdgeS004G013082F00LogUp_exact q11EdgeS004G013082F00LogY_exact q11EdgeS004G013082F00LogH0_exact q11EdgeS004G013082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00LogDown = N3.frac (1025497513093) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082F00LogUp = N3.frac (512748756547) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082F00LogY = N3.frac (-74014114683) (2125009140869) := rfl
  have hBridge7 : q11EdgeS004G013082F00LogH0 = N3.frac (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092) (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385) := rfl
  have hBridge8 : q11EdgeS004G013082F00LogP6 = N3.frac (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561) (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1025497513093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025497513092 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2125009140869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125009140868 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-74014114683 : Int) * 1 < (0 : Int) * 2125009140869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74014114682 rfl
  have hBridge16 : q11EdgeS004G013082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G013082F00LogY) = N3.frac (74014114683) (2125009140869) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74014114683) (2125009140869))
  have hInt18 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-74014114683 : Int) * (723176767785829438687524506485200568769574667873128096509155518849485379769731271482289132921008747224341783140224617640786092 : Int) * (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) = (-53525288226981640057295955824368612139168127669093338628978128531608179113808698459581555287380172197108590666529300720444966711559388836 : Int) * 2125009140869 * 722884237210701541693576186564526640014383535995227725011778242118888019758020311431104198887530711885516652943381354956843385 := rfl
  have hBridge22 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0) = N3.frac (-53525288226981640057295955824368612139168127669093338628978128531608179113808698459581555287380172197108590666529300720444966711559388836) (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-53525288226981640057295955824368612139168127669093338628978128531608179113808698459581555287380172197108590666529300720444966711559388836 : Int) * (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) = (-107050576453963280114591911648737224278336255338186677257956257063216358227617396919163110574760344394217181333058601440889933423118777672 : Int) * 1 * 1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) = N3.frac (-107050576453963280114591911648737224278336255338186677257956257063216358227617396919163110574760344394217181333058601440889933423118777672) (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18017329998201906781499948919008338705065703434178209675137535448065456234616307794882237443450826280312985253412920719598894271777578443510016596120010824601109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74014114683 : Int) * (27025552702114448493268703132605321676787359462503052134253030845326891551008859517256248307046049303651883223408926554950718228561 : Int) * (18017329998201906781499948919008338705065703434178209675137535448065456234616307794882237443450826280312985253412920719598894271777578443510016596120010824601109 : Int) = (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 2125009140869 * 8478707056683017537158643317278850698190588571986371882655233323861401591985976028059071913011862522109282184875663405825135778999771949949925754961 := rfl
  have hBridge32 : ((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) = N3.frac (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163) (18017329998201906781499948919008338705065703434178209675137535448065456234616307794882237443450826280312985253412920719598894271777578443510016596120010824601109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2125009140869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-74014114683 : Int) * (-74014114683 : Int) * (4515663848776805486075161 : Int) = (5478089172308276190489 : Int) * 2125009140869 * 2125009140869 := rfl
  have hBridge37 : (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) = N3.frac (5478089172308276190489) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G013082F00LogY ^ 2) = (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogY) := pow_two q11EdgeS004G013082F00LogY
  have hBridge39 : (q11EdgeS004G013082F00LogY ^ 2) = N3.frac (5478089172308276190489) (4515663848776805486075161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4515663848776805486075161 - (5478089172308276190489 : Int) * 1) * (4515663848776805486075161 : Int) = (4510185759604497209884672 : Int) * 1 * 4515663848776805486075161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2)) = N3.frac (4510185759604497209884672) (4515663848776805486075161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18017329998201906781499948919008338705065703434178209675137535448065456234616307794882237443450826280312985253412920719598894271777578443510016596120010824601109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4515663848776805486075161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17995472627130366375486856334751503733354352030449985000756908387086592296382880425719712719993567102892430046423185211899107650637620307608305784078327368122368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4510185759604497209884672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 4515663848776805486075161 * (17995472627130366375486856334751503733354352030449985000756908387086592296382880425719712719993567102892430046423185211899107650637620307608305784078327368122368 : Int) = (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 18017329998201906781499948919008338705065703434178209675137535448065456234616307794882237443450826280312985253412920719598894271777578443510016596120010824601109 * (4510185759604497209884672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))) = N3.frac (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163) (17995472627130366375486856334751503733354352030449985000756908387086592296382880425719712719993567102892430046423185211899107650637620307608305784078327368122368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17995472627130366375486856334751503733354352030449985000756908387086592296382880425719712719993567102892430046423185211899107650637620307608305784078327368122368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * (8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 : Int) = (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 1 * 17995472627130366375486856334751503733354352030449985000756908387086592296382880425719712719993567102892430046423185211899107650637620307608305784078327368122368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2)))) = N3.frac (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163) (8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G013082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G013082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G013082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G013082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((512748756547 : Int) * 1099511627776 - (1025497513093 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1025497513093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1025497513093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1025497513093 : Int) = (1 : Int) * 1099511627776 * (1025497513093 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) / q11EdgeS004G013082F00LogDown) = N3.frac (1) (1025497513093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-107050576453963280114591911648737224278336255338186677257956257063216358227617396919163110574760344394217181333058601440889933423118777672 : Int) * 8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 - (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565) * (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) = (-241408992740058840702468305172896067530510107244887801459596995299753861575317702470563269931829510398909739478001395388566860738504817447021760450800423487869547 : Int) * 1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 * 8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) = N3.frac (-241408992740058840702468305172896067530510107244887801459596995299753861575317702470563269931829510398909739478001395388566860738504817447021760450800423487869547) (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G013082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-241408992740058840702468305172896067530510107244887801459596995299753861575317702470563269931829510398909739478001395388566860738504817447021760450800423487869547 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) * (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Int) = (663952224330021190389601814081931017302446764296389827581157170101534502757689391049092601803559068676790087128748655476080536763788187381239201020485740009047046113771729323909 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogK : Rat) * L2.lo)) = N3.frac (663952224330021190389601814081931017302446764296389827581157170101534502757689391049092601803559068676790087128748655476080536763788187381239201020485740009047046113771729323909) (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-107050576453963280114591911648737224278336255338186677257956257063216358227617396919163110574760344394217181333058601440889933423118777672 : Int) * 8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 + (2000272357065759327372086347191331635161845482262446138902131737526360985880273472659239979696030890122562775606312000244046560381932460061163 : Int) * 1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565) * (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) = (-241408992740058839162258590232261385454003619907562442384975973957670334620676264575265310804018936451294955112057609994193523521644577259105908956712429240774037 : Int) * 1536135611862855284047040115467682015928628395627877204811288265191005301023607439266462553562010143620693709755407253196674896131035801565 * 8997736313565183187743428167375751866677176015224992500378454193543296148191440212859856359996783551446215023211592605949553825318810153804152892039163684061184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) = N3.frac (-241408992740058839162258590232261385454003619907562442384975973957670334620676264575265310804018936451294955112057609994193523521644577259105908956712429240774037) (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1025497513093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-241408992740058839162258590232261385454003619907562442384975973957670334620676264575265310804018936451294955112057609994193523521644577259105908956712429240774037 : Int) * 1025497513093 + (1 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) * (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) = (-241408992736680841228090570734194017609378335809851947649944328783619325621956805779100687814915953847950324392123585027930539682084431270074487159169097084235157 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 * 1025497513093 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) / q11EdgeS004G013082F00LogDown)) = N3.frac (-241408992736680841228090570734194017609378335809851947649944328783619325621956805779100687814915953847950324392123585027930539682084431270074487159169097084235157) (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G013082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-241408992736680841228090570734194017609378335809851947649944328783619325621956805779100687814915953847950324392123585027930539682084431270074487159169097084235157 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840) * (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Int) = (663952224330343341524547694960462457703807794013678307120614949491270621292854988133615334458900662418856713599474105549566550119828166899826218838924704102377256474327877286011 : Int) * 3464128480722595527281219844439664468670712765861622112645704864514169017053704481951044698598761667306792783936463153290578222747741909214598863435078018363555840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) / q11EdgeS004G013082F00LogDown)) + ((q11EdgeS004G013082F00LogK : Rat) * L2.hi)) = N3.frac (663952224330343341524547694960462457703807794013678307120614949491270621292854988133615334458900662418856713599474105549566550119828166899826218838924704102377256474327877286011) (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2209747131844 : Int) * 330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 ≤ (663952224330021190389601814081931017302446764296389827581157170101534502757689391049092601803559068676790087128748655476080536763788187381239201020485740009047046113771729323909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41915528964246950818986241186740397008113878436966426888708964132314701731261460542910528196729828310758952115935199779815425035630726107151790425788305421688999821656545296384 rfl
  have hInt115 : (663952224330021190389601814081931017302446764296389827581157170101534502757689391049092601803559068676790087128748655476080536763788187381239201020485740009047046113771729323909 : Int) * 1099511627776 < ((2209747131844 : Int)+1) * 330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288449507115407316232826869588221500715152033224336341117206187894259339354335051483975906224691381721398257655837485584962924149143854773451891466137317362311000178343454703615 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogK : Rat) * L2.lo))) = N3.frac (2209747131844) 1099511627776 := root129_rdn_cert (2209747131844 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2209747131846 : Int)-1) * 330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 < (663952224330343341524547694960462457703807794013678307120614949491270621292854988133615334458900662418856713599474105549566550119828166899826218838924704102377256474327877286011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65759411658824006187470098506175049592213194176957496117857409805751008764214586466330610433080175350911364232987878283431597666168954279889946094578260849279110276731723841535 rfl
  have hInt119 : (663952224330343341524547694960462457703807794013678307120614949491270621292854988133615334458900662418856713599474105549566550119828166899826218838924704102377256474327877286011 : Int) * 1099511627776 ≤ (2209747131846 : Int) * 330365036079654267051813110774961897723265911661302768005915152026574041085596512026886434421421210032157209771772685364778349184774580880603681891925622784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264605624420830260864343012268786848131052717484345271888057742220823032321381925560555823988341034681245845538784807081346751518605626600713735797347361934720889723268276158464 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) / q11EdgeS004G013082F00LogDown)) + ((q11EdgeS004G013082F00LogK : Rat) * L2.hi))) = N3.frac (2209747131846) 1099511627776 := root129_rup_cert (2209747131846 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G013082F00LogPositive.lo = N3.frac (552436782961) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G013082F00LogPositive.hi = N3.frac (1104873565923) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2209747131844 : Int) * 274877906944 = (552436782961 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogK : Rat) * L2.lo))) = q11EdgeS004G013082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2209747131846 : Int) * 549755813888 = (1104873565923 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G013082F00LogY * q11EdgeS004G013082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G013082F00LogY) * q11EdgeS004G013082F00LogP6) / ((1 : Rat) - (q11EdgeS004G013082F00LogY ^ 2))))) + ((q11EdgeS004G013082F00LogUp - q11EdgeS004G013082F00LogDown) / q11EdgeS004G013082F00LogDown)) + ((q11EdgeS004G013082F00LogK : Rat) * L2.hi))) = q11EdgeS004G013082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G013082F00LogValue : QI := ⟨((552436782961 : Rat) / 274877906944), ((1104873565923 : Rat) / 549755813888)⟩
theorem q11EdgeS004G013082F00LogValue_exact : logI q11EdgeS004G013082F00LogArgument = q11EdgeS004G013082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082F00LogArgument q11EdgeS004G013082F00LogK q11EdgeS004G013082F00LogPositive q11EdgeS004G013082F00LogValue q11EdgeS004G013082F00LogK_exact q11EdgeS004G013082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00LogArgument = N3.frac (232325619860038605385788481397241440164163401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (232325619860038605385788481397241440164163401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232325619860038605385788481397241440164163400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F00LogPositive.lo = N3.frac (552436782961) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G013082F00LogPositive.hi = N3.frac (1104873565923) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G013082F00LogValue.lo = N3.frac (552436782961) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G013082F00LogValue.hi = N3.frac (1104873565923) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (552436782961 : Int) * 274877906944 = (552436782961 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G013082F00LogPositive.lo = q11EdgeS004G013082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1104873565923 : Int) * 549755813888 = (1104873565923 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G013082F00LogPositive.hi = q11EdgeS004G013082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082F00AtanMagnitude : Rat := ((14734892842108559019549 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082F00AtanReduced : Rat := ((3899814456050000000000 : Rat) / 14734892842108559019549)
def q11EdgeS004G013082F00AtanRatio : Rat := ((864364982091440980451 : Rat) / 62839385824484236078196)
def q11EdgeS004G013082F00AtanDown : Rat := ((3780985985 : Rat) / 274877906944)
def q11EdgeS004G013082F00AtanUp : Rat := ((15123943941 : Rat) / 1099511627776)
def q11EdgeS004G013082F00AtanIndex : Nat := 1
theorem q11EdgeS004G013082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082F00AtanArgument = q11EdgeS004G013082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082F00AtanArgument = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (14734892842108559019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14734892842108559019549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082F00AtanMagnitude = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14734892842108559019549 : Int) * 3899814456050000000000 = (14734892842108559019549 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082F00AtanArgument = q11EdgeS004G013082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082F00AtanMagnitude = q11EdgeS004G013082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G013082F00AtanMagnitude = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (14734892842108559019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10835078386058559019548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (14734892842108559019549 : Int) = (3899814456050000000000 : Int) * 1 * (14734892842108559019549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082F00AtanMagnitude) = N3.frac (3899814456050000000000) (14734892842108559019549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082F00AtanReduced = N3.frac (3899814456050000000000) (14734892842108559019549) := rfl
  have hInt14 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 14734892842108559019549 = (3899814456050000000000 : Int) * 14734892842108559019549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082F00AtanMagnitude) = q11EdgeS004G013082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082F00AtanIndex_exact : atIdx q11EdgeS004G013082F00AtanReduced = q11EdgeS004G013082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G013082F00AtanReduced = N3.frac (3899814456050000000000) (14734892842108559019549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14734892842108559019549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14734892842108559019548 rfl
  have hInt12 : (1 : Int) * 14734892842108559019549 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16463622806291440980451 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14734892842108559019549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14734892842108559019548 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3899814456050000000000 : Int) * 8 < (3 : Int) * 14734892842108559019549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13006162877925677058646 rfl
  have hBridge25 : q11EdgeS004G013082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082F00AtanIndex]
theorem q11EdgeS004G013082F00AtanRatio_exact : (q11EdgeS004G013082F00AtanReduced - (q11EdgeS004G013082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082F00AtanReduced * ((q11EdgeS004G013082F00AtanIndex : Rat) / 4)) = q11EdgeS004G013082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G013082F00AtanReduced = N3.frac (3899814456050000000000) (14734892842108559019549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58939571368434236078196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (1 : Int) * 14734892842108559019549) * (58939571368434236078196 : Int) = (864364982091440980451 : Int) * 14734892842108559019549 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082F00AtanReduced - ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (864364982091440980451) (58939571368434236078196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (14734892842108559019549 : Int) = (974953614012500000000 : Int) * 14734892842108559019549 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082F00AtanReduced * ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (14734892842108559019549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14734892842108559019549 + (974953614012500000000 : Int) * 1) * (14734892842108559019549 : Int) = (15709846456121059019549 : Int) * 1 * 14734892842108559019549 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082F00AtanReduced * ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15709846456121059019549) (14734892842108559019549) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58939571368434236078196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14734892842108559019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62839385824484236078196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15709846456121059019549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (864364982091440980451 : Int) * 14734892842108559019549 * (62839385824484236078196 : Int) = (864364982091440980451 : Int) * 58939571368434236078196 * (15709846456121059019549 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F00AtanReduced - ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F00AtanReduced * ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (864364982091440980451) (62839385824484236078196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082F00AtanRatio = N3.frac (864364982091440980451) (62839385824484236078196) := rfl
  have hInt35 : (62839385824484236078196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (62839385824484236078196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (864364982091440980451 : Int) * 62839385824484236078196 = (864364982091440980451 : Int) * 62839385824484236078196 := rfl
  have hBridge38 : ((q11EdgeS004G013082F00AtanReduced - ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082F00AtanReduced * ((q11EdgeS004G013082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082F00AtanDown_exact : rdn q11EdgeS004G013082F00AtanRatio = q11EdgeS004G013082F00AtanDown := by
  have hBridge1 : q11EdgeS004G013082F00AtanRatio = N3.frac (864364982091440980451) (62839385824484236078196) := rfl
  have hInt2 : 0 < (62839385824484236078196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15123943940 : Int) * 62839385824484236078196 ≤ (864364982091440980451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18403095432750644274736 rfl
  have hInt4 : (864364982091440980451 : Int) * 1099511627776 < ((15123943940 : Int)+1) * 62839385824484236078196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44436290391733591803459 rfl
  have hBridge5 : (rdn q11EdgeS004G013082F00AtanRatio) = N3.frac (15123943940) 1099511627776 := root129_rdn_cert (15123943940 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15123943940 : Int) * 274877906944 = (3780985985 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082F00AtanRatio) = q11EdgeS004G013082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082F00AtanUp_exact : rup q11EdgeS004G013082F00AtanRatio = q11EdgeS004G013082F00AtanUp := by
  have hBridge1 : q11EdgeS004G013082F00AtanRatio = N3.frac (864364982091440980451) (62839385824484236078196) := rfl
  have hInt2 : 0 < (62839385824484236078196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15123943941 : Int)-1) * 62839385824484236078196 < (864364982091440980451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18403095432750644274735 rfl
  have hInt4 : (864364982091440980451 : Int) * 1099511627776 ≤ (15123943941 : Int) * 62839385824484236078196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44436290391733591803460 rfl
  have hBridge5 : (rup q11EdgeS004G013082F00AtanRatio) = N3.frac (15123943941) 1099511627776 := root129_rup_cert (15123943941 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082F00AtanUp = N3.frac (15123943941) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15123943941 : Int) * 1099511627776 = (15123943941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082F00AtanRatio) = q11EdgeS004G013082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082F00AtanH0 : Rat := ((243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999 : Rat) / (99 * 2 ^ 380))
def q11EdgeS004G013082F00AtanH1 : Rat := ((1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673 : Rat) / (99 * 2 ^ 304))
def q11EdgeS004G013082F00AtanH2 : Rat := ((42698785030272402349879804454072719058481331231840582740020982674424019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS004G013082F00AtanH3 : Rat := ((565106926538530557729226560606274516865131081279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G013082F00AtanH4 : Rat := ((831007838289888659828471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G013082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082F00AtanP1 : Rat := ((14295855018766420225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G013082F00AtanP2 : Rat := ((204371470717589045163513278061289050625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G013082F00AtanP3 : Rat := ((2921664915350719840733595434133863394288083004220048890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G013082F00AtanP4 : Rat := ((41767698043270356546861235742491485866647652216249237400159745226513812890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G013082F00AtanP5 : Rat := ((597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G013082F00AtanP6 : Rat := ((8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G013082F00AtanH6_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 6 0 = q11EdgeS004G013082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082F00AtanH5_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 5 1 = q11EdgeS004G013082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14295855018766420225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH6)) = q11EdgeS004G013082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 5 0 q11EdgeS004G013082F00AtanH6 q11EdgeS004G013082F00AtanH5 q11EdgeS004G013082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c0242499674f079 : q11EdgeS004G013082F00AtanH4 = N3.frac (831007838289888659828471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanH4_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 4 2 = q11EdgeS004G013082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH4 = N3.frac (831007838289888659828471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4c0242499674f079
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14295855018766420225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-14295855018766420225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH5) = N3.frac (-14295855018766420225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-14295855018766420225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831007838289888659828471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH5)) = N3.frac (831007838289888659828471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831007838289888659828471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831007838289888659828471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH5)) = q11EdgeS004G013082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 4 1 q11EdgeS004G013082F00AtanH5 q11EdgeS004G013082F00AtanH4 q11EdgeS004G013082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e5b89b539a2ee39b : q11EdgeS004G013082F00AtanH3 = N3.frac (565106926538530557729226560606274516865131081279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanH3_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 3 3 = q11EdgeS004G013082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH3 = N3.frac (565106926538530557729226560606274516865131081279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5b89b539a2ee39b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH4 = N3.frac (831007838289888659828471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4c0242499674f079
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14295855018766420225 : Int) * (831007838289888659828471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-11879967575650738550669042246508163205225975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH4) = N3.frac (-11879967575650738550669042246508163205225975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-11879967575650738550669042246508163205225975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565106926538530557729226560606274516865131081279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH4)) = N3.frac (565106926538530557729226560606274516865131081279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565106926538530557729226560606274516865131081279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565106926538530557729226560606274516865131081279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH4)) = q11EdgeS004G013082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 3 2 q11EdgeS004G013082F00AtanH4 q11EdgeS004G013082F00AtanH3 q11EdgeS004G013082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_858066a40fb514b1 : q11EdgeS004G013082F00AtanH2 = N3.frac (42698785030272402349879804454072719058481331231840582740020982674424019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanH2_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 2 4 = q11EdgeS004G013082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH2 = N3.frac (42698785030272402349879804454072719058481331231840582740020982674424019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_858066a40fb514b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH3 = N3.frac (565106926538530557729226560606274516865131081279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e5b89b539a2ee39b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14295855018766420225 : Int) * (565106926538530557729226560606274516865131081279 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-1154098098842216974549488753275185711981106692736814009427192066825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH3) = N3.frac (-1154098098842216974549488753275185711981106692736814009427192066825) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-1154098098842216974549488753275185711981106692736814009427192066825 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42698785030272402349879804454072719058481331231840582740020982674424019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH3)) = N3.frac (42698785030272402349879804454072719058481331231840582740020982674424019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42698785030272402349879804454072719058481331231840582740020982674424019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42698785030272402349879804454072719058481331231840582740020982674424019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH3)) = q11EdgeS004G013082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 2 3 q11EdgeS004G013082F00AtanH3 q11EdgeS004G013082F00AtanH2 q11EdgeS004G013082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66659a4c2a55248a : q11EdgeS004G013082F00AtanH1 = N3.frac (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanH1_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 1 5 = q11EdgeS004G013082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH1 = N3.frac (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66659a4c2a55248a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH2 = N3.frac (42698785030272402349879804454072719058481331231840582740020982674424019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_858066a40fb514b1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14295855018766420225 : Int) * (42698785030272402349879804454072719058481331231840582740020982674424019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-122083128054049643494114440124379927948348198011438273236195988235838734065386100077476855 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH2) = N3.frac (-122083128054049643494114440124379927948348198011438273236195988235838734065386100077476855) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-122083128054049643494114440124379927948348198011438273236195988235838734065386100077476855 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH2)) = N3.frac (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH2)) = q11EdgeS004G013082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 1 4 q11EdgeS004G013082F00AtanH2 q11EdgeS004G013082F00AtanH1 q11EdgeS004G013082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8d300827c118721 : q11EdgeS004G013082F00AtanH0 = N3.frac (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanH0_exact : hsum (-q11EdgeS004G013082F00AtanDown ^ 2) 0 6 = q11EdgeS004G013082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge8 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (-14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082F00AtanH0 = N3.frac (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8d300827c118721
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082F00AtanH1 = N3.frac (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_66659a4c2a55248a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14295855018766420225 : Int) * (1075432912376554603906245209040027289107226963657602902062645961270877487540976394764756337673 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-15374232997744955974480142237443943415858117077393147019916166654951213669258467083665880644665152867503516636425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH1) = N3.frac (-15374232997744955974480142237443943415858117077393147019916166654951213669258467083665880644665152867503516636425) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-15374232997744955974480142237443943415858117077393147019916166654951213669258467083665880644665152867503516636425 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH1)) = N3.frac (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082F00AtanDown ^ 2)) * q11EdgeS004G013082F00AtanH1)) = q11EdgeS004G013082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082F00AtanDown ^ 2) 0 5 q11EdgeS004G013082F00AtanH1 q11EdgeS004G013082F00AtanH0 q11EdgeS004G013082F00AtanH1_exact hBridge33
theorem q11EdgeS004G013082F00AtanP0_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c65e2d42394209e4 : q11EdgeS004G013082F00AtanP1 = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP1_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP1 = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c65e2d42394209e4
  have hBridge2 : q11EdgeS004G013082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP0 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14295855018766420225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (14295855018766420225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP0 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 0 q11EdgeS004G013082F00AtanP0 q11EdgeS004G013082F00AtanP1 q11EdgeS004G013082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fe30d54bd6af6ae : q11EdgeS004G013082F00AtanP2 = N3.frac (204371470717589045163513278061289050625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP2_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP2 = N3.frac (204371470717589045163513278061289050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3fe30d54bd6af6ae
  have hBridge2 : q11EdgeS004G013082F00AtanP1 = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c65e2d42394209e4
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14295855018766420225 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (204371470717589045163513278061289050625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP1 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (204371470717589045163513278061289050625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204371470717589045163513278061289050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (204371470717589045163513278061289050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP1 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 1 q11EdgeS004G013082F00AtanP1 q11EdgeS004G013082F00AtanP2 q11EdgeS004G013082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a6d131caaef01dd : q11EdgeS004G013082F00AtanP3 = N3.frac (2921664915350719840733595434133863394288083004220048890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP3_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP3 = N3.frac (2921664915350719840733595434133863394288083004220048890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a6d131caaef01dd
  have hBridge2 : q11EdgeS004G013082F00AtanP2 = N3.frac (204371470717589045163513278061289050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3fe30d54bd6af6ae
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204371470717589045163513278061289050625 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2921664915350719840733595434133863394288083004220048890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP2 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (2921664915350719840733595434133863394288083004220048890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2921664915350719840733595434133863394288083004220048890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2921664915350719840733595434133863394288083004220048890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP2 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 2 q11EdgeS004G013082F00AtanP2 q11EdgeS004G013082F00AtanP3 q11EdgeS004G013082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2e90130f103ad0e2 : q11EdgeS004G013082F00AtanP4 = N3.frac (41767698043270356546861235742491485866647652216249237400159745226513812890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP4_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP4 = N3.frac (41767698043270356546861235742491485866647652216249237400159745226513812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e90130f103ad0e2
  have hBridge2 : q11EdgeS004G013082F00AtanP3 = N3.frac (2921664915350719840733595434133863394288083004220048890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0a6d131caaef01dd
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2921664915350719840733595434133863394288083004220048890625 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (41767698043270356546861235742491485866647652216249237400159745226513812890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP3 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (41767698043270356546861235742491485866647652216249237400159745226513812890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41767698043270356546861235742491485866647652216249237400159745226513812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (41767698043270356546861235742491485866647652216249237400159745226513812890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP3 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 3 q11EdgeS004G013082F00AtanP3 q11EdgeS004G013082F00AtanP4 q11EdgeS004G013082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8a8919d98b79347 : q11EdgeS004G013082F00AtanP5 = N3.frac (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP5_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP5 = N3.frac (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8a8919d98b79347
  have hBridge2 : q11EdgeS004G013082F00AtanP4 = N3.frac (41767698043270356546861235742491485866647652216249237400159745226513812890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2e90130f103ad0e2
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41767698043270356546861235742491485866647652216249237400159745226513812890625 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP4 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP4 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 4 q11EdgeS004G013082F00AtanP4 q11EdgeS004G013082F00AtanP5 q11EdgeS004G013082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f14ae475dcc7a737 : q11EdgeS004G013082F00AtanP6 = N3.frac (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanP6_exact : (q11EdgeS004G013082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G013082F00AtanP6 = N3.frac (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f14ae475dcc7a737
  have hBridge2 : q11EdgeS004G013082F00AtanP5 = N3.frac (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d8a8919d98b79347
  have hBridge3 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3780985985 : Int) * (3780985985 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (14295855018766420225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082F00AtanDown ^ 2) = (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanDown) := pow_two q11EdgeS004G013082F00AtanDown
  have hBridge10 : (q11EdgeS004G013082F00AtanDown ^ 2) = N3.frac (14295855018766420225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (597104955694206916303150675539453475390529284432085895233046456982367885631201883847490712890625 : Int) * (14295855018766420225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082F00AtanP5 * (q11EdgeS004G013082F00AtanDown ^ 2)) = N3.frac (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082F00AtanP5 * (q11EdgeS004G013082F00AtanDown ^ 2)) = q11EdgeS004G013082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082F00AtanDown ^ 2) 5 q11EdgeS004G013082F00AtanP5 q11EdgeS004G013082F00AtanP6 q11EdgeS004G013082F00AtanP5_exact hBridge19
def q11EdgeS004G013082F00AtanSeries : QI := ⟨((905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645 : Rat) / (1287 * 2 ^ 494)), ((905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS004G013082F00AtanShifted : QI := ⟨((8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313 : Rat) / (613689422607421875 * 2 ^ 494)), ((8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G013082F00AtanPositive : QI := ⟨((41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Rat) / (613689422607421875 * 2 ^ 494)), ((41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS004G013082F00AtanValue : QI := ⟨((1442628947301 : Rat) / 1099511627776), ((1442628947303 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c4927b19981d6c76 : q11EdgeS004G013082F00AtanSeries.lo = N3.frac (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03e832c5b590736c : q11EdgeS004G013082F00AtanSeries.hi = N3.frac (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanSeries_exact : atser q11EdgeS004G013082F00AtanRatio = q11EdgeS004G013082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082F00AtanRatio q11EdgeS004G013082F00AtanDown q11EdgeS004G013082F00AtanUp q11EdgeS004G013082F00AtanH0 q11EdgeS004G013082F00AtanP6 q11EdgeS004G013082F00AtanSeries
    q11EdgeS004G013082F00AtanDown_exact q11EdgeS004G013082F00AtanUp_exact q11EdgeS004G013082F00AtanH0_exact q11EdgeS004G013082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00AtanDown = N3.frac (3780985985) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G013082F00AtanUp = N3.frac (15123943941) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082F00AtanH0 = N3.frac (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e8d300827c118721
  have hBridge7 : q11EdgeS004G013082F00AtanP6 = N3.frac (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f14ae475dcc7a737
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3780985985 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3780985985 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (3780985985 : Int) * (243784539107193095170002080477401166475515028618927558110910149272115452247469732191042106571455750374623507173386999 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (921745925723981505526549058705895919666574168865039002947624349992126476249619809126033547491550593214109980274123208200209015 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) = N3.frac (921745925723981505526549058705895919666574168865039002947624349992126476249619809126033547491550593214109980274123208200209015) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3780985985 : Int) * (8536125877591328932454471690110402732095087509510225842617897740522342968318746764510443269424656389265293212890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) = N3.frac (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat)) = N3.frac (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((921745925723981505526549058705895919666574168865039002947624349992126476249619809126033547491550593214109980274123208200209015 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) - ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat))) = N3.frac (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((921745925723981505526549058705895919666574168865039002947624349992126476249619809126033547491550593214109980274123208200209015 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (32274972309368640251135369110886695832757235560806718125123087067078145342576480529378081387832204821252778084855074462890625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (905386989595001425789916628598426463073916745636020804131921062976096769979899579246459994908575033072962701375299812525426754561014533119892285415395 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) + ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat))) = N3.frac (905386989595001425789916628598426463073916745636020804131921062976096769979899579246459994908575033072962701375299812525426754561014533119892285415395) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15123943941 : Int) * 274877906944 - (3780985985 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G013082F00AtanUp - q11EdgeS004G013082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((905386989595001425789916628598426463073916745636020804131921062976096769979899579246459994908575033072962701375299812525426754561014533119892285415395 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) + ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F00AtanUp - q11EdgeS004G013082F00AtanDown)) = N3.frac (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082F00AtanSeries.lo = N3.frac (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4927b19981d6c76
  have hBridge52 : q11EdgeS004G013082F00AtanSeries.hi = N3.frac (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03e832c5b590736c
  have hInt53 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) - ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat))) = q11EdgeS004G013082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanH0) + ((q11EdgeS004G013082F00AtanDown * q11EdgeS004G013082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G013082F00AtanUp - q11EdgeS004G013082F00AtanDown)) = q11EdgeS004G013082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_212f13a69b589bee : q11EdgeS004G013082F00AtanShifted.lo = N3.frac (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7ddf50d8b7a3475 : q11EdgeS004G013082F00AtanShifted.hi = N3.frac (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanShifted_exact : atanS q11EdgeS004G013082F00AtanReduced = q11EdgeS004G013082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082F00AtanReduced q11EdgeS004G013082F00AtanRatio q11EdgeS004G013082F00AtanIndex q11EdgeS004G013082F00AtanSeries q11EdgeS004G013082F00AtanShifted
    q11EdgeS004G013082F00AtanIndex_exact q11EdgeS004G013082F00AtanRatio_exact q11EdgeS004G013082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082F00AtanSeries.lo = N3.frac (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c4927b19981d6c76
  have hBridge9 : q11EdgeS004G013082F00AtanSeries.hi = N3.frac (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_03e832c5b590736c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (905386989595001425789910238153909208083147020832936848566146177043455730249710804875220713435797202929817884515185021748872146510953731815148633071645 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082F00AtanSeries.lo) = N3.frac (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (905386989654869677832697176959193166482035903121661535729014076965362554706010476129784355057106737538153978743408699905091687105043911186838017400803 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082F00AtanSeries.hi) = N3.frac (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082F00AtanShifted.lo = N3.frac (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_212f13a69b589bee
  have hBridge21 : q11EdgeS004G013082F00AtanShifted.hi = N3.frac (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7ddf50d8b7a3475
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082F00AtanSeries.lo) = q11EdgeS004G013082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082F00AtanSeries.hi) = q11EdgeS004G013082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_eaca0018923ac9b3 : q11EdgeS004G013082F00AtanPositive.lo = N3.frac (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5302910f4e2fd246 : q11EdgeS004G013082F00AtanPositive.hi = N3.frac (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G013082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082F00AtanPositive_exact : atanP q11EdgeS004G013082F00AtanMagnitude = q11EdgeS004G013082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082F00AtanMagnitude q11EdgeS004G013082F00AtanReduced q11EdgeS004G013082F00AtanShifted q11EdgeS004G013082F00AtanPositive
    q11EdgeS004G013082F00AtanReduced_exact q11EdgeS004G013082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00AtanMagnitude = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (14734892842108559019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10835078386058559019548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082F00AtanShifted.lo = N3.frac (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_212f13a69b589bee
  have hBridge24 : q11EdgeS004G013082F00AtanShifted.hi = N3.frac (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e7ddf50d8b7a3475
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (8121162934165321893014523585219612542861859923407645159920294873772038953194405156904607613123756340291987767636607584866100825349553470864949113567224664081464299071 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F00AtanShifted.hi) = N3.frac (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) - (8121162934136774485781076215969979271533180907576646886754553443388737534671412643264594861189008625599610861597390524788132340270100247647179805064139132774308901313 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F00AtanShifted.lo) = N3.frac (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082F00AtanPositive.lo = N3.frac (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eaca0018923ac9b3
  have hBridge46 : q11EdgeS004G013082F00AtanPositive.hi = N3.frac (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5302910f4e2fd246
  have hInt47 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082F00AtanShifted.hi) = q11EdgeS004G013082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082F00AtanShifted.lo) = q11EdgeS004G013082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082F00AtanValue_exact : atanI q11EdgeS004G013082F00AtanArgument = q11EdgeS004G013082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082F00AtanArgument q11EdgeS004G013082F00AtanMagnitude q11EdgeS004G013082F00AtanPositive q11EdgeS004G013082F00AtanValue
    q11EdgeS004G013082F00AtanMagnitude_exact q11EdgeS004G013082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00AtanArgument = N3.frac (14734892842108559019549) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (14734892842108559019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14734892842108559019549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082F00AtanPositive.lo = N3.frac (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_eaca0018923ac9b3
  have hBridge10 : q11EdgeS004G013082F00AtanPositive.hi = N3.frac (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5302910f4e2fd246
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1442628947301 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24244575163172363541723338915444542211987355936839646156048554851136399466406684991352139597515977701583708743227621228655837290670917421624544152931092214739657293824 rfl
  have hInt13 : (41183315954815715864154332737259206471758565126195183883195130079996506338452274765200564126292466895107983977202713905852172813179313159517043286079787569958108262849 : Int) * 1099511627776 < ((1442628947301 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7143630963832964597246314480991434627844251950737055962355624891346830438757677142201250673130226727187363603282146924988237277291926509541045351068907785260342706175 rfl
  have hBridge14 : (rdn q11EdgeS004G013082F00AtanPositive.lo) = N3.frac (1442628947301) 1099511627776 := root129_rdn_cert (1442628947301 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1442628947303 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24244575404757597256804116040170002107219572357431842907334804169020741696933729690017052035621258547910838130004877594810220349415294882130197450225933702531280535551 rfl
  have hInt17 : (41183315954844263271544721137143866383782092409008362040560029549817691267567288177552993027753036420468127834595161988073996659991315223503032967422687320921091608127 : Int) * 1099511627776 ≤ (1442628947303 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7143630722247730882165537356265974732612035530144859211069375573462488208230632443536338235024945880860234216504890558833854218547549049035392053774066297468719464448 rfl
  have hBridge18 : (rup q11EdgeS004G013082F00AtanPositive.hi) = N3.frac (1442628947303) 1099511627776 := root129_rup_cert (1442628947303 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082F00AtanValue.lo = N3.frac (1442628947301) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G013082F00AtanValue.hi = N3.frac (1442628947303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1442628947301 : Int) * 1099511627776 = (1442628947301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082F00AtanPositive.lo) = q11EdgeS004G013082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1442628947303 : Int) * 1099511627776 = (1442628947303 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082F00AtanPositive.hi) = q11EdgeS004G013082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082F00 : EV := ⟨⟨((511197756603 : Rat) / 549755813888), ((1022395513211 : Rat) / 1099511627776)⟩, ⟨((552436782961 : Rat) / 549755813888), ((1104873565923 : Rat) / 1099511627776)⟩, ⟨((1442628947301 : Rat) / 1099511627776), ((1442628947303 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G013082F00AtU_exact : edge q11EdgeS004G013082F00U q11EdgeS004G013082Y = q11EdgeS004G013082F00 := by
  refine q11Edge082_exact q11EdgeS004G013082F00U q11EdgeS004G013082Y q11EdgeS004G013082F00LogArgument q11EdgeS004G013082F00AtanArgument q11EdgeS004G013082F00LogValue q11EdgeS004G013082F00AtanValue q11EdgeS004G013082F00
    q11EdgeS004G013082F00LogArgument_exact q11EdgeS004G013082F00AtanArgument_exact q11EdgeS004G013082F00LogValue_exact q11EdgeS004G013082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082F00U = N3.frac (14734892842108559019549) (5580025277611661005000) := rfl
  have hBridge5 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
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
  have hInt17 : 0 < (5580025277611661005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5580025277611661004999 rfl
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (14734892842108559019549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14734892842108559019549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082F00LogValue.lo = N3.frac (552436782961) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G013082F00LogValue.hi = N3.frac (1104873565923) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (552436782961 : Int) * (549755813888 : Int) = (552436782961 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) = N3.frac (552436782961) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1104873565923 : Int) * (1099511627776 : Int) = (1104873565923 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) = N3.frac (1104873565923) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082F00AtanValue.lo = N3.frac (1442628947301) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G013082F00AtanValue.hi = N3.frac (1442628947303) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((552436782961 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (2680969073 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) - (1 : Rat)) = N3.frac (2680969073) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14734892842108559019549 : Int) * (2680969073 : Int) * (3067651338009011840603327037440000 : Int) = (39503792003662118840006071408077 : Int) * 5580025277611661005000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) - (1 : Rat))) = N3.frac (39503792003662118840006071408077) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (1442628947301 : Int) * (9586410431278162001885396992 : Int) = (8790601911563489735345390625 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.lo) = N3.frac (8790601911563489735345390625) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((39503792003662118840006071408077 : Int) * 9586410431278162001885396992 + (8790601911563489735345390625 : Int) * 3067651338009011840603327037440000) * (3067651338009011840603327037440000 : Int) = (2852496403703978834150531071408077 : Int) * 3067651338009011840603327037440000 * 9586410431278162001885396992 := rfl
  have hBridge57 : ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.lo)) = N3.frac (2852496403703978834150531071408077) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1104873565923 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (5361938147 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) - (1 : Rat)) = N3.frac (5361938147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14734892842108559019549 : Int) * (5361938147 : Int) * (6135302676018023681206654074880000 : Int) = (79007584022059130522120701835703 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) - (1 : Rat))) = N3.frac (79007584022059130522120701835703) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (1442628947303 : Int) * (9586410431278162001885396992 : Int) = (8790601911575676655520546875 : Int) * 1116005055522332201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.hi) = N3.frac (8790601911575676655520546875) (9586410431278162001885396992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9586410431278162001885396992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((79007584022059130522120701835703 : Int) * 9586410431278162001885396992 + (8790601911575676655520546875 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (5704992807430492190055270701835703 : Int) * 6135302676018023681206654074880000 * 9586410431278162001885396992 := rfl
  have hBridge77 : ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.hi)) = N3.frac (5704992807430492190055270701835703) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3067651338009011840603327037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1022395513206 : Int) * 3067651338009011840603327037440000 ≤ (2852496403703978834150531071408077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951568558131941424235658191306752 rfl
  have hInt80 : (2852496403703978834150531071408077 : Int) * 1099511627776 < ((1022395513206 : Int)+1) * 3067651338009011840603327037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2116082779877070416367668846133247 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.lo))) = N3.frac (1022395513206) 1099511627776 := root129_rdn_cert (1022395513206 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1022395513211 : Int)-1) * 6135302676018023681206654074880000 < (5704992807430492190055270701835703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138895107315323829820387678486527 rfl
  have hInt84 : (5704992807430492190055270701835703 : Int) * 1099511627776 ≤ (1022395513211 : Int) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3996407568702699851386266396393472 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.hi))) = N3.frac (1022395513211) 1099511627776 := root129_rup_cert (1022395513211 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082F00.g.lo = N3.frac (511197756603) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1022395513206 : Int) * 549755813888 = (511197756603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.lo))) = q11EdgeS004G013082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082F00.g.hi = N3.frac (1022395513211) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1022395513211 : Int) * 1099511627776 = (1022395513211 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082F00AtanValue.hi))) = q11EdgeS004G013082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082F00.l.lo = N3.frac (552436782961) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (552436782961 : Int) * 549755813888 = (552436782961 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.lo) = q11EdgeS004G013082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082F00.l.hi = N3.frac (1104873565923) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1104873565923 : Int) * 1099511627776 = (1104873565923 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082F00LogValue.hi) = q11EdgeS004G013082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082F00.a.lo = N3.frac (1442628947301) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1442628947301 : Int) * 1099511627776 = (1442628947301 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G013082F00AtanValue.lo = q11EdgeS004G013082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082F00.a.hi = N3.frac (1442628947303) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1442628947303 : Int) * 1099511627776 = (1442628947303 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G013082F00AtanValue.hi = q11EdgeS004G013082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082F00_exact : edge (q11EdgeS004G013082X + frequencyEdge 0) q11EdgeS004G013082Y = q11EdgeS004G013082F00 := by
  rw [q11EdgeS004G013082F00U_exact]
  exact q11EdgeS004G013082F00AtU_exact

end Li2Lean.P0.Q11Data
end
