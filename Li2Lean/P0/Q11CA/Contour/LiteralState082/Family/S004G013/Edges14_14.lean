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
def q11EdgeS004G013082E0U : Rat := ((11944880203302728517049 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082E0LogArgument : Rat := ((157888715862869990331058440716928686683668401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082E0AtanArgument : Rat := ((11944880203302728517049 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082E0U_exact : q11EdgeS004G013082X = q11EdgeS004G013082E0U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082E0U = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11944880203302728517049 : Int) * 5580025277611661005000 = (11944880203302728517049 : Int) * 5580025277611661005000 := rfl
  have hBridge6 : q11EdgeS004G013082X = q11EdgeS004G013082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G013082E0LogArgument_exact : q11EdgeS004G013082E0U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082E0LogArgument := by
  have hBridge1 : q11EdgeS004G013082E0U = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11944880203302728517049 : Int) * (11944880203302728517049 : Int) * (31136682098785094467084575955037610025000000 : Int) = (142680163071253432949455940716928686683668401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082E0U * q11EdgeS004G013082E0U) = N3.frac (142680163071253432949455940716928686683668401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0U ^ 2) = (q11EdgeS004G013082E0U * q11EdgeS004G013082E0U) := pow_two q11EdgeS004G013082E0U
  have hBridge8 : (q11EdgeS004G013082E0U ^ 2) = N3.frac (142680163071253432949455940716928686683668401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((142680163071253432949455940716928686683668401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082E0U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082E0LogArgument = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 = (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082E0U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082E0AtanArgument_exact : q11EdgeS004G013082E0U / q11EdgeS004G013082Y = q11EdgeS004G013082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G013082E0U = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11944880203302728517049 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (11944880203302728517049 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082E0U / q11EdgeS004G013082Y) = N3.frac (11944880203302728517049) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082E0AtanArgument = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11944880203302728517049 : Int) * 3899814456050000000000 = (11944880203302728517049 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082E0U / q11EdgeS004G013082Y) = q11EdgeS004G013082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082E0LogK : Int := 2
def q11EdgeS004G013082E0LogDown : Rat := ((696929101321 : Rat) / 549755813888)
def q11EdgeS004G013082E0LogUp : Rat := ((1393858202643 : Rat) / 1099511627776)
def q11EdgeS004G013082E0LogY : Rat := ((147173287433 : Rat) / 1246684915209)
theorem q11EdgeS004G013082E0LogK_exact : logRed q11EdgeS004G013082E0LogArgument = q11EdgeS004G013082E0LogK := by
  have hBridge1 : q11EdgeS004G013082E0LogArgument = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9814697842316368147075644925273085254108399 : Int) * 157888715862869990331058440716928686683668401 + (49768630902580220888713751989032269473646073 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082E0LogArgument.num = (157888715862869990331058440716928686683668401 : Int) ∧ q11EdgeS004G013082E0LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (-9814697842316368147075644925273085254108399) (49768630902580220888713751989032269473646073) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 157888715862869990331058440716928686683668401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157888715862869990331058440716928686683668401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157888715862869990331058440716928686683668401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157888715862869990331058440716928686683668401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G013082E0LogArgument / pow2z (2 : Int)) = N3.frac (157888715862869990331058440716928686683668401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (124546728395140377868338303820150440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124546728395140377868338303820150440099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (157888715862869990331058440716928686683668401 : Int) * 3 ≤ (4 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24520765991951540480177893129815700348994797 rfl
  have hBridge42 : (q11EdgeS004G013082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (124546728395140377868338303820150440100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124546728395140377868338303820150440099999999 rfl
  have hInt45 : (2 : Int) * 124546728395140377868338303820150440100000000 ≤ (157888715862869990331058440716928686683668401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224572690798329215256498714510485179851005203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G013082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157888715862869990331058440716928686683668401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G013082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G013082E0LogDown_exact : rdn (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK) = q11EdgeS004G013082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G013082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogArgument = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157888715862869990331058440716928686683668401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK) = N3.frac (157888715862869990331058440716928686683668401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1393858202642 : Int) * 124546728395140377868338303820150440100000000 ≤ (157888715862869990331058440716928686683668401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54823205120703799696841875038856034325106176 rfl
  have hInt18 : (157888715862869990331058440716928686683668401 : Int) * 1099511627776 < ((1393858202642 : Int)+1) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69723523274436578171496428781294405774893823 rfl
  have hBridge19 : (rdn (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK)) = N3.frac (1393858202642) 1099511627776 := root129_rdn_cert (1393858202642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082E0LogDown = N3.frac (696929101321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393858202642 : Int) * 549755813888 = (696929101321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK)) = q11EdgeS004G013082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082E0LogUp_exact : rup (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK) = q11EdgeS004G013082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G013082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G013082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G013082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogArgument = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := rfl
  have hInt10 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (124546728395140377868338303820150440100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157888715862869990331058440716928686683668401 : Int) * 1 * (124546728395140377868338303820150440100000000 : Int) = (157888715862869990331058440716928686683668401 : Int) * 31136682098785094467084575955037610025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK) = N3.frac (157888715862869990331058440716928686683668401) (124546728395140377868338303820150440100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (124546728395140377868338303820150440100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1393858202643 : Int)-1) * 124546728395140377868338303820150440100000000 < (157888715862869990331058440716928686683668401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54823205120703799696841875038856034325106175 rfl
  have hInt18 : (157888715862869990331058440716928686683668401 : Int) * 1099511627776 ≤ (1393858202643 : Int) * 124546728395140377868338303820150440100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69723523274436578171496428781294405774893824 rfl
  have hBridge19 : (rup (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK)) = N3.frac (1393858202643) 1099511627776 := root129_rup_cert (1393858202643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G013082E0LogUp = N3.frac (1393858202643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1393858202643 : Int) * 1099511627776 = (1393858202643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G013082E0LogArgument / pow2z q11EdgeS004G013082E0LogK)) = q11EdgeS004G013082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G013082E0LogY_exact : logCoordinate q11EdgeS004G013082E0LogDown = q11EdgeS004G013082E0LogY := by
  have hBridge1 : q11EdgeS004G013082E0LogDown = N3.frac (696929101321) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((696929101321 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (147173287433 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082E0LogDown - (1 : Rat)) = N3.frac (147173287433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((696929101321 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1246684915209 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082E0LogDown + (1 : Rat)) = N3.frac (1246684915209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147173287433 : Int) * 549755813888 * (1246684915209 : Int) = (147173287433 : Int) * 549755813888 * (1246684915209 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082E0LogDown - (1 : Rat)) / (q11EdgeS004G013082E0LogDown + (1 : Rat))) = N3.frac (147173287433) (1246684915209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082E0LogDown = ((q11EdgeS004G013082E0LogDown - (1 : Rat)) / (q11EdgeS004G013082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082E0LogDown = N3.frac (147173287433) (1246684915209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt23 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147173287433 : Int) * 1246684915209 = (147173287433 : Int) * 1246684915209 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082E0LogDown = q11EdgeS004G013082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082E0LogH0 : Rat := ((389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268 : Rat) / 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265)
def q11EdgeS004G013082E0LogH1 : Rat := ((83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227 : Rat) / 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065)
def q11EdgeS004G013082E0LogH2 : Rat := ((32444205802143238707508263675725209825609016836625442508306483765857911648 : Rat) / 160604772870883679194988735870697297909483358307391065094050673481375565865)
def q11EdgeS004G013082E0LogH3 : Rat := ((2984779115171537097691705229396097860532005860255 : Rat) / 20666885532330981313967292677322085294693272785733)
def q11EdgeS004G013082E0LogH4 : Rat := ((213474022774208822669332 : Rat) / 1899606228434042968294499)
def q11EdgeS004G013082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082E0LogP1 : Rat := ((21659976533836435729489 : Rat) / 1554223277809671519513681)
def q11EdgeS004G013082E0LogP2 : Rat := ((469154583446345056633888576892839795584201121 : Rat) / 2415609997285439374359813429816867112366746169761)
def q11EdgeS004G013082E0LogP3 : Rat := ((10161877268189641847558634099172051638694419829812574398566926557169 : Rat) / 3754397287890787305856879539834482288793117466926024898302483276188000241)
def q11EdgeS004G013082E0LogP4 : Rat := ((220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641 : Rat) / 5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121)
def q11EdgeS004G013082E0LogP5 : Rat := ((4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449 : Rat) / 9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401)
def q11EdgeS004G013082E0LogP6 : Rat := ((103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561 : Rat) / 14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081)
theorem q11EdgeS004G013082E0LogH6_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 6 0 = q11EdgeS004G013082E0LogH6 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082E0LogH5_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 5 1 = q11EdgeS004G013082E0LogH5 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1554223277809671519513681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH6)) = q11EdgeS004G013082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 5 0 q11EdgeS004G013082E0LogH6 q11EdgeS004G013082E0LogH5 q11EdgeS004G013082E0LogH6_exact hBridge32
theorem q11EdgeS004G013082E0LogH4_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 4 2 = q11EdgeS004G013082E0LogH4 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH4 = N3.frac (213474022774208822669332) (1899606228434042968294499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17096456055906386714650491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (1 : Int) * (17096456055906386714650491 : Int) = (21659976533836435729489 : Int) * 1554223277809671519513681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH5) = N3.frac (21659976533836435729489) (17096456055906386714650491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17096456055906386714650491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1899606228434042968294499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17096456055906386714650491 + (21659976533836435729489 : Int) * 9) * (1899606228434042968294499 : Int) = (213474022774208822669332 : Int) * 9 * 17096456055906386714650491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH5)) = N3.frac (213474022774208822669332) (1899606228434042968294499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1899606228434042968294499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1899606228434042968294499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213474022774208822669332 : Int) * 1899606228434042968294499 = (213474022774208822669332 : Int) * 1899606228434042968294499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH5)) = q11EdgeS004G013082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 4 1 q11EdgeS004G013082E0LogH5 q11EdgeS004G013082E0LogH4 q11EdgeS004G013082E0LogH5_exact hBridge32
theorem q11EdgeS004G013082E0LogH3_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 3 3 = q11EdgeS004G013082E0LogH3 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH3 = N3.frac (2984779115171537097691705229396097860532005860255) (20666885532330981313967292677322085294693272785733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH4 = N3.frac (213474022774208822669332) (1899606228434042968294499) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1899606228434042968294499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2952412218904425901995327525331726470670467540819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (213474022774208822669332 : Int) * (2952412218904425901995327525331726470670467540819 : Int) = (4623842323873027956625386294910198551648331348 : Int) * 1554223277809671519513681 * 1899606228434042968294499 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH4) = N3.frac (4623842323873027956625386294910198551648331348) (2952412218904425901995327525331726470670467540819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2952412218904425901995327525331726470670467540819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20666885532330981313967292677322085294693272785733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2952412218904425901995327525331726470670467540819 + (4623842323873027956625386294910198551648331348 : Int) * 7) * (20666885532330981313967292677322085294693272785733 : Int) = (2984779115171537097691705229396097860532005860255 : Int) * 7 * 2952412218904425901995327525331726470670467540819 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH4)) = N3.frac (2984779115171537097691705229396097860532005860255) (20666885532330981313967292677322085294693272785733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20666885532330981313967292677322085294693272785733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20666885532330981313967292677322085294693272785733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2984779115171537097691705229396097860532005860255 : Int) * 20666885532330981313967292677322085294693272785733 = (2984779115171537097691705229396097860532005860255 : Int) * 20666885532330981313967292677322085294693272785733 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH4)) = q11EdgeS004G013082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 3 2 q11EdgeS004G013082E0LogH4 q11EdgeS004G013082E0LogH3 q11EdgeS004G013082E0LogH4_exact hBridge32
theorem q11EdgeS004G013082E0LogH2_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 2 4 = q11EdgeS004G013082E0LogH2 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH2 = N3.frac (32444205802143238707508263675725209825609016836625442508306483765857911648) (160604772870883679194988735870697297909483358307391065094050673481375565865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH3 = N3.frac (2984779115171537097691705229396097860532005860255) (20666885532330981313967292677322085294693272785733) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20666885532330981313967292677322085294693272785733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32120954574176735838997747174139459581896671661478213018810134696275113173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (2984779115171537097691705229396097860532005860255 : Int) * (32120954574176735838997747174139459581896671661478213018810134696275113173 : Int) = (64650245593300573702103300317150048742469035029445897899269813916559695 : Int) * 1554223277809671519513681 * 20666885532330981313967292677322085294693272785733 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH3) = N3.frac (64650245593300573702103300317150048742469035029445897899269813916559695) (32120954574176735838997747174139459581896671661478213018810134696275113173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32120954574176735838997747174139459581896671661478213018810134696275113173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160604772870883679194988735870697297909483358307391065094050673481375565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32120954574176735838997747174139459581896671661478213018810134696275113173 + (64650245593300573702103300317150048742469035029445897899269813916559695 : Int) * 5) * (160604772870883679194988735870697297909483358307391065094050673481375565865 : Int) = (32444205802143238707508263675725209825609016836625442508306483765857911648 : Int) * 5 * 32120954574176735838997747174139459581896671661478213018810134696275113173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH3)) = N3.frac (32444205802143238707508263675725209825609016836625442508306483765857911648) (160604772870883679194988735870697297909483358307391065094050673481375565865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160604772870883679194988735870697297909483358307391065094050673481375565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160604772870883679194988735870697297909483358307391065094050673481375565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32444205802143238707508263675725209825609016836625442508306483765857911648 : Int) * 160604772870883679194988735870697297909483358307391065094050673481375565865 = (32444205802143238707508263675725209825609016836625442508306483765857911648 : Int) * 160604772870883679194988735870697297909483358307391065094050673481375565865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH3)) = q11EdgeS004G013082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 2 3 q11EdgeS004G013082E0LogH3 q11EdgeS004G013082E0LogH2 q11EdgeS004G013082E0LogH3_exact hBridge32
theorem q11EdgeS004G013082E0LogH1_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 1 5 = q11EdgeS004G013082E0LogH1 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH1 = N3.frac (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227) (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH2 = N3.frac (32444205802143238707508263675725209825609016836625442508306483765857911648) (160604772870883679194988735870697297909483358307391065094050673481375565865) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160604772870883679194988735870697297909483358307391065094050673481375565865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (32444205802143238707508263675725209825609016836625442508306483765857911648 : Int) * (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) = (702740736333382484457053168387768102608293303536099848112097981077720596598751254585216990187872 : Int) * 1554223277809671519513681 * 160604772870883679194988735870697297909483358307391065094050673481375565865 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH2) = N3.frac (702740736333382484457053168387768102608293303536099848112097981077720596598751254585216990187872) (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 + (702740736333382484457053168387768102608293303536099848112097981077720596598751254585216990187872 : Int) * 3) * (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) = (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227 : Int) * 3 * 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH2)) = N3.frac (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227) (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227 : Int) * 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 = (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227 : Int) * 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH2)) = q11EdgeS004G013082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 1 4 q11EdgeS004G013082E0LogH2 q11EdgeS004G013082E0LogH1 q11EdgeS004G013082E0LogH2_exact hBridge32
theorem q11EdgeS004G013082E0LogH0_exact : hsum (q11EdgeS004G013082E0LogY ^ 2) 0 6 = q11EdgeS004G013082E0LogH0 := by
  have hBridge1 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt2 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge6 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge8 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E0LogH0 = N3.frac (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268) (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E0LogH1 = N3.frac (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227) (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065) := rfl
  have hInt19 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21659976533836435729489 : Int) * (83907966244087595903047091429136511037541877351483129322913319488646842868480436665580410651554227 : Int) * (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) = (1817444579848877098211698739261383703164102022596939414327581037848509705485025506014258654864467810317875936652386500003 : Int) * 1554223277809671519513681 * 249615676523262640255770114782246228804800752143841088424403664522707366815645056232985580984099065 := rfl
  have hBridge23 : ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH1) = N3.frac (1817444579848877098211698739261383703164102022596939414327581037848509705485025506014258654864467810317875936652386500003) (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 + (1817444579848877098211698739261383703164102022596939414327581037848509705485025506014258654864467810317875936652386500003 : Int) * 1) * (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) = (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268 : Int) * 1 * 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH1)) = N3.frac (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268) (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268 : Int) * 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 = (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268 : Int) * 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082E0LogY ^ 2) * q11EdgeS004G013082E0LogH1)) = q11EdgeS004G013082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 0 5 q11EdgeS004G013082E0LogH1 q11EdgeS004G013082E0LogH0 q11EdgeS004G013082E0LogH1_exact hBridge32
theorem q11EdgeS004G013082E0LogP0_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082E0LogP0 := by
  have hBridge1 : q11EdgeS004G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082E0LogP1_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082E0LogP1 := by
  have hBridge1 : q11EdgeS004G013082E0LogP1 = N3.frac (21659976533836435729489) (1554223277809671519513681) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21659976533836435729489 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP0 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21659976533836435729489 : Int) * 1554223277809671519513681 = (21659976533836435729489 : Int) * 1554223277809671519513681 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP0 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 0 q11EdgeS004G013082E0LogP0 q11EdgeS004G013082E0LogP1 q11EdgeS004G013082E0LogP0_exact hBridge19
theorem q11EdgeS004G013082E0LogP2_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082E0LogP2 := by
  have hBridge1 : q11EdgeS004G013082E0LogP2 = N3.frac (469154583446345056633888576892839795584201121) (2415609997285439374359813429816867112366746169761) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP1 = N3.frac (21659976533836435729489) (1554223277809671519513681) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2415609997285439374359813429816867112366746169761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21659976533836435729489 : Int) * (21659976533836435729489 : Int) * (2415609997285439374359813429816867112366746169761 : Int) = (469154583446345056633888576892839795584201121 : Int) * 1554223277809671519513681 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP1 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (469154583446345056633888576892839795584201121) (2415609997285439374359813429816867112366746169761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2415609997285439374359813429816867112366746169761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2415609997285439374359813429816867112366746169761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (469154583446345056633888576892839795584201121 : Int) * 2415609997285439374359813429816867112366746169761 = (469154583446345056633888576892839795584201121 : Int) * 2415609997285439374359813429816867112366746169761 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP1 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 1 q11EdgeS004G013082E0LogP1 q11EdgeS004G013082E0LogP2 q11EdgeS004G013082E0LogP1_exact hBridge19
theorem q11EdgeS004G013082E0LogP3_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082E0LogP3 := by
  have hBridge1 : q11EdgeS004G013082E0LogP3 = N3.frac (10161877268189641847558634099172051638694419829812574398566926557169) (3754397287890787305856879539834482288793117466926024898302483276188000241) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP2 = N3.frac (469154583446345056633888576892839795584201121) (2415609997285439374359813429816867112366746169761) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (2415609997285439374359813429816867112366746169761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3754397287890787305856879539834482288793117466926024898302483276188000241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (469154583446345056633888576892839795584201121 : Int) * (21659976533836435729489 : Int) * (3754397287890787305856879539834482288793117466926024898302483276188000241 : Int) = (10161877268189641847558634099172051638694419829812574398566926557169 : Int) * 2415609997285439374359813429816867112366746169761 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP2 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (10161877268189641847558634099172051638694419829812574398566926557169) (3754397287890787305856879539834482288793117466926024898302483276188000241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3754397287890787305856879539834482288793117466926024898302483276188000241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3754397287890787305856879539834482288793117466926024898302483276188000241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10161877268189641847558634099172051638694419829812574398566926557169 : Int) * 3754397287890787305856879539834482288793117466926024898302483276188000241 = (10161877268189641847558634099172051638694419829812574398566926557169 : Int) * 3754397287890787305856879539834482288793117466926024898302483276188000241 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP2 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 2 q11EdgeS004G013082E0LogP2 q11EdgeS004G013082E0LogP3 q11EdgeS004G013082E0LogP2_exact hBridge19
theorem q11EdgeS004G013082E0LogP4_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082E0LogP4 := by
  have hBridge1 : q11EdgeS004G013082E0LogP4 = N3.frac (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641) (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP3 = N3.frac (10161877268189641847558634099172051638694419829812574398566926557169) (3754397287890787305856879539834482288793117466926024898302483276188000241) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (3754397287890787305856879539834482288793117466926024898302483276188000241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10161877268189641847558634099172051638694419829812574398566926557169 : Int) * (21659976533836435729489 : Int) * (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 : Int) = (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641 : Int) * 3754397287890787305856879539834482288793117466926024898302483276188000241 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP3 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641) (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641 : Int) * 5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 = (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641 : Int) * 5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP3 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 3 q11EdgeS004G013082E0LogP3 q11EdgeS004G013082E0LogP4 q11EdgeS004G013082E0LogP3_exact hBridge19
theorem q11EdgeS004G013082E0LogP5_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082E0LogP5 := by
  have hBridge1 : q11EdgeS004G013082E0LogP5 = N3.frac (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449) (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP4 = N3.frac (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641) (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (220106023168713547037590667502756581070026733655122360171179125955425435566111339777656641 : Int) * (21659976533836435729489 : Int) * (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 : Int) = (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449 : Int) * 5835171658985360421563457228675885868164173426739142326804241508323029354131962353498364230797121 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP4 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449) (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449 : Int) * 9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 = (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449 : Int) * 9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP4 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 4 q11EdgeS004G013082E0LogP4 q11EdgeS004G013082E0LogP5 q11EdgeS004G013082E0LogP4_exact hBridge19
theorem q11EdgeS004G013082E0LogP6_exact : (q11EdgeS004G013082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082E0LogP6 := by
  have hBridge1 : q11EdgeS004G013082E0LogP6 = N3.frac (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561) (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081) := rfl
  have hBridge2 : q11EdgeS004G013082E0LogP5 = N3.frac (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449) (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401) := rfl
  have hBridge3 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hInt4 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge8 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge10 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge9.trans hBridge8
  have hInt11 : (9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4767491296790394270687451178007577123665737727458295015708867909805301749525090877944318185965525028577800386449 : Int) * (21659976533836435729489 : Int) * (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 : Int) = (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561 : Int) * 9069159622410325673182301541650997400838784739533406979786850529086815464608059921573356995796781807257681777336894912401 * 1554223277809671519513681 := rfl
  have hBridge15 : (q11EdgeS004G013082E0LogP5 * (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561) (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561 : Int) * 14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 = (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561 : Int) * 14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 := rfl
  have hBridge19 : (q11EdgeS004G013082E0LogP5 * (q11EdgeS004G013082E0LogY ^ 2)) = q11EdgeS004G013082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0LogY ^ 2) 5 q11EdgeS004G013082E0LogP5 q11EdgeS004G013082E0LogP6 q11EdgeS004G013082E0LogP5_exact hBridge19
def q11EdgeS004G013082E0LogPositive : QI := ⟨((892530676033 : Rat) / 549755813888), ((223132669009 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082E0LogPositive_exact : logPos q11EdgeS004G013082E0LogArgument q11EdgeS004G013082E0LogK = q11EdgeS004G013082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082E0LogArgument q11EdgeS004G013082E0LogK q11EdgeS004G013082E0LogDown q11EdgeS004G013082E0LogUp q11EdgeS004G013082E0LogY q11EdgeS004G013082E0LogH0 q11EdgeS004G013082E0LogP6 q11EdgeS004G013082E0LogPositive
    q11EdgeS004G013082E0LogDown_exact q11EdgeS004G013082E0LogUp_exact q11EdgeS004G013082E0LogY_exact q11EdgeS004G013082E0LogH0_exact q11EdgeS004G013082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0LogDown = N3.frac (696929101321) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082E0LogUp = N3.frac (1393858202643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082E0LogY = N3.frac (147173287433) (1246684915209) := rfl
  have hBridge7 : q11EdgeS004G013082E0LogH0 = N3.frac (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268) (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265) := rfl
  have hBridge8 : q11EdgeS004G013082E0LogP6 = N3.frac (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561) (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (696929101321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696929101320 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1246684915209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1246684915208 rfl
  have hInt15 : (0 : Int) * 1246684915209 ≤ (147173287433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147173287433 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147173287433 : Int) * (389775939538512808673232375798776272516823226991526015771876187004340060135940922151096752363949022898563151967175113308268 : Int) * (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) = (57364606384169174964217763816634773324778763114074462174491625427677798888863338389650438991852291774009733567167522331962069899396044 : Int) * 1246684915209 * 387958494958663931575020677059514888813659124968929076357548605966491550430455896645082493709084555088245276030522726808265 := rfl
  have hBridge21 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0) = N3.frac (57364606384169174964217763816634773324778763114074462174491625427677798888863338389650438991852291774009733567167522331962069899396044) (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (57364606384169174964217763816634773324778763114074462174491625427677798888863338389650438991852291774009733567167522331962069899396044 : Int) * (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) = (114729212768338349928435527633269546649557526228148924348983250855355597777726676779300877983704583548019467134335044663924139798792088 : Int) * 1 * 483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) = N3.frac (114729212768338349928435527633269546649557526228148924348983250855355597777726676779300877983704583548019467134335044663924139798792088) (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17572645969811177327885187017393279855003262602995982419530120824703124711746065398892009984189016075732931761091495117948341145784692743762666118973304253929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147173287433 : Int) * (103263749613749378183571174329357710550382358277882199478306873343668216138281652535790086536500777308620113824327031239747495425294561 : Int) * (17572645969811177327885187017393279855003262602995982419530120824703124711746065398892009984189016075732931761091495117948341145784692743762666118973304253929 : Int) = (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 1246684915209 * 14095498995321699258599717533556535325920701238194219957131292355183975743792981138653848976916803103819797091547512248365426869608283122616058081 := rfl
  have hBridge31 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) = N3.frac (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913) (17572645969811177327885187017393279855003262602995982419530120824703124711746065398892009984189016075732931761091495117948341145784692743762666118973304253929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1246684915209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (147173287433 : Int) * (147173287433 : Int) * (1554223277809671519513681 : Int) = (21659976533836435729489 : Int) * 1246684915209 * 1246684915209 := rfl
  have hBridge36 : (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) = N3.frac (21659976533836435729489) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082E0LogY ^ 2) = (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogY) := pow_two q11EdgeS004G013082E0LogY
  have hBridge38 : (q11EdgeS004G013082E0LogY ^ 2) = N3.frac (21659976533836435729489) (1554223277809671519513681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1554223277809671519513681 - (21659976533836435729489 : Int) * 1) * (1554223277809671519513681 : Int) = (1532563301275835083784192 : Int) * 1 * 1554223277809671519513681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2)) = N3.frac (1532563301275835083784192) (1554223277809671519513681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17572645969811177327885187017393279855003262602995982419530120824703124711746065398892009984189016075732931761091495117948341145784692743762666118973304253929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1554223277809671519513681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17327749946969511843437010578132207826571368449565975728856745613468280957188425239419261444304062451255468582134078877025354022631202550957427904244065763328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1532563301275835083784192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 1554223277809671519513681 * (17327749946969511843437010578132207826571368449565975728856745613468280957188425239419261444304062451255468582134078877025354022631202550957427904244065763328 : Int) = (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 17572645969811177327885187017393279855003262602995982419530120824703124711746065398892009984189016075732931761091495117948341145784692743762666118973304253929 * (1532563301275835083784192 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))) = N3.frac (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913) (17327749946969511843437010578132207826571368449565975728856745613468280957188425239419261444304062451255468582134078877025354022631202550957427904244065763328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17327749946969511843437010578132207826571368449565975728856745613468280957188425239419261444304062451255468582134078877025354022631202550957427904244065763328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * (8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 : Int) = (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 1 * 17327749946969511843437010578132207826571368449565975728856745613468280957188425239419261444304062451255468582134078877025354022631202550957427904244065763328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2)))) = N3.frac (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913) (8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G013082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G013082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G013082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G013082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1393858202643 : Int) * 549755813888 - (696929101321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1393858202642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (696929101321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1393858202642 : Int) = (1 : Int) * 1099511627776 * (696929101321 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) / q11EdgeS004G013082E0LogDown) = N3.frac (1) (1393858202642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((114729212768338349928435527633269546649557526228148924348983250855355597777726676779300877983704583548019467134335044663924139798792088 : Int) * 8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 - (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385) * (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) = (791234014822749302185717927239908865502843185109950003793753480700299652137727870969982533291173225544818938695789542853151043382879367411461616019602858341527 : Int) * 483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 * 8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) = N3.frac (791234014822749302185717927239908865502843185109950003793753480700299652137727870969982533291173225544818938695789542853151043382879367411461616019602858341527) (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((791234014822749302185717927239908865502843185109950003793753480700299652137727870969982533291173225544818938695789542853151043382879367411461616019602858341527 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) * (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Int) = (516447659299923707172683270724573752104762523742869919016754427847814328493163337072982584257330845703493755834322928364574608328323036128187294306772051063051804404594936551 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogK : Rat) * L2.lo)) = N3.frac (516447659299923707172683270724573752104762523742869919016754427847814328493163337072982584257330845703493755834322928364574608328323036128187294306772051063051804404594936551) (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((114729212768338349928435527633269546649557526228148924348983250855355597777726676779300877983704583548019467134335044663924139798792088 : Int) * 8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 + (15197665503313679964235739877987913345106239442883143830335100118787208164305694923360067725588372344869472160472859036438928478568729004744551913 : Int) * 483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385) * (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) = (791234014834451504623269460812370385208893878385681808164773501449657679229194021256497918382160477693521985401339036416715144840937342339959537353256163314537 : Int) * 483662003392153197495531230602363090607329688812918480318345170396431670043607856960188736236520354473200551460707025766909322725402385 * 8663874973484755921718505289066103913285684224782987864428372806734140478594212619709630722152031225627734291067039438512677011315601275478713952122032881664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) = N3.frac (791234014834451504623269460812370385208893878385681808164773501449657679229194021256497918382160477693521985401339036416715144840937342339959537353256163314537) (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1393858202642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((791234014834451504623269460812370385208893878385681808164773501449657679229194021256497918382160477693521985401339036416715144840937342339959537353256163314537 : Int) * 1393858202642 + (1 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) * (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) = (791234014836844568608163444993667821583198397386038120756398727359101750855591460283880142734856018092256171051221470092587927604759005538798323335737905220457 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 * 1393858202642 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) / q11EdgeS004G013082E0LogDown)) = N3.frac (791234014836844568608163444993667821583198397386038120756398727359101750855591460283880142734856018092256171051221470092587927604759005538798323335737905220457) (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((791234014836844568608163444993667821583198397386038120756398727359101750855591460283880142734856018092256171051221470092587927604759005538798323335737905220457 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640) * (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Int) = (516447659301267936530318454200386875630389513236113042736530125890863663913149435970447612792429907313201936072235010205392082657890111714028613258841148568721265630403458329 : Int) * 3335591864791631029861624536290450006614988426541450327804923530592644084258771858588207828028532021866677702060810183827380649356506491059304871566982659440640 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) / q11EdgeS004G013082E0LogDown)) + ((q11EdgeS004G013082E0LogK : Rat) * L2.hi)) = N3.frac (516447659301267936530318454200386875630389513236113042736530125890863663913149435970447612792429907313201936072235010205392082657890111714028613258841148568721265630403458329) (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1785061352066 : Int) * 318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 ≤ (516447659299923707172683270724573752104762523742869919016754427847814328493163337072982584257330845703493755834322928364574608328323036128187294306772051063051804404594936551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212109675029193271713252440805336315070862585296589783191242466980237598589939729819408410491515135375756860048516245318216536255333240926383775669665247110145181117449240576 rfl
  have hInt114 : (516447659299923707172683270724573752104762523742869919016754427847814328493163337072982584257330845703493755834322928364574608328323036128187294306772051063051804404594936551 : Int) * 1099511627776 < ((1785061352066 : Int)+1) * 318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105997154117347468286673605212353390455011402525127510338737575533861912009079498027519978869726398081682343410347030574745027747324314754778569412330016889854818882550759423 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogK : Rat) * L2.lo))) = N3.frac (1785061352066) 1099511627776 := root129_rdn_cert (1785061352066 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1785061352072 : Int)-1) * 318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 < (516447659301267936530318454200386875630389513236113042736530125890863663913149435970447612792429907313201936072235010205392082657890111714028613258841148568721265630403458329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99571338414237009173327183561979056155688960637537152461174764713668247638736035245824443585659525818068895128351584460798279006462881948863971945579628111789262938574946303 rfl
  have hInt118 : (516447659301267936530318454200386875630389513236113042736530125890863663913149435970447612792429907313201936072235010205392082657890111714028613258841148568721265630403458329 : Int) * 1099511627776 ≤ (1785061352072 : Int) * 318106829146540739999926046017689705525873987821717293529980042514099510599019227846928389361241533457439203458863275892961564002657555681162345081995264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218535490732303730826598862455710649370185027184180141068805277800431262960283192601103945775582007639370308330511691432163284996194673732298373136415635888210737061425053696 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) / q11EdgeS004G013082E0LogDown)) + ((q11EdgeS004G013082E0LogK : Rat) * L2.hi))) = N3.frac (1785061352072) 1099511627776 := root129_rup_cert (1785061352072 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082E0LogPositive.lo = N3.frac (892530676033) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G013082E0LogPositive.hi = N3.frac (223132669009) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1785061352066 : Int) * 549755813888 = (892530676033 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogK : Rat) * L2.lo))) = q11EdgeS004G013082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1785061352072 : Int) * 137438953472 = (223132669009 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E0LogY * q11EdgeS004G013082E0LogP6) / ((1 : Rat) - (q11EdgeS004G013082E0LogY ^ 2))))) + ((q11EdgeS004G013082E0LogUp - q11EdgeS004G013082E0LogDown) / q11EdgeS004G013082E0LogDown)) + ((q11EdgeS004G013082E0LogK : Rat) * L2.hi))) = q11EdgeS004G013082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082E0LogValue : QI := ⟨((892530676033 : Rat) / 549755813888), ((223132669009 : Rat) / 137438953472)⟩
theorem q11EdgeS004G013082E0LogValue_exact : logI q11EdgeS004G013082E0LogArgument = q11EdgeS004G013082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082E0LogArgument q11EdgeS004G013082E0LogK q11EdgeS004G013082E0LogPositive q11EdgeS004G013082E0LogValue q11EdgeS004G013082E0LogK_exact q11EdgeS004G013082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0LogArgument = N3.frac (157888715862869990331058440716928686683668401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (157888715862869990331058440716928686683668401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157888715862869990331058440716928686683668400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082E0LogPositive.lo = N3.frac (892530676033) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G013082E0LogPositive.hi = N3.frac (223132669009) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G013082E0LogValue.lo = N3.frac (892530676033) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G013082E0LogValue.hi = N3.frac (223132669009) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (892530676033 : Int) * 549755813888 = (892530676033 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G013082E0LogPositive.lo = q11EdgeS004G013082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (223132669009 : Int) * 137438953472 = (223132669009 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G013082E0LogPositive.hi = q11EdgeS004G013082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082E0AtanMagnitude : Rat := ((11944880203302728517049 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082E0AtanReduced : Rat := ((3899814456050000000000 : Rat) / 11944880203302728517049)
def q11EdgeS004G013082E0AtanRatio : Rat := ((3654377620897271482951 : Rat) / 51679335269260914068196)
def q11EdgeS004G013082E0AtanDown : Rat := ((77749271841 : Rat) / 1099511627776)
def q11EdgeS004G013082E0AtanUp : Rat := ((38874635921 : Rat) / 549755813888)
def q11EdgeS004G013082E0AtanIndex : Nat := 1
theorem q11EdgeS004G013082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082E0AtanArgument = q11EdgeS004G013082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082E0AtanArgument = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (11944880203302728517049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11944880203302728517049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082E0AtanMagnitude = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11944880203302728517049 : Int) * 3899814456050000000000 = (11944880203302728517049 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082E0AtanArgument = q11EdgeS004G013082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082E0AtanMagnitude = q11EdgeS004G013082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G013082E0AtanMagnitude = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (1 : Int) * 3899814456050000000000 < (11944880203302728517049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8045065747252728517048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3899814456050000000000 * (11944880203302728517049 : Int) = (3899814456050000000000 : Int) * 1 * (11944880203302728517049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G013082E0AtanMagnitude) = N3.frac (3899814456050000000000) (11944880203302728517049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G013082E0AtanReduced = N3.frac (3899814456050000000000) (11944880203302728517049) := rfl
  have hInt14 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3899814456050000000000 : Int) * 11944880203302728517049 = (3899814456050000000000 : Int) * 11944880203302728517049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G013082E0AtanMagnitude) = q11EdgeS004G013082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G013082E0AtanIndex_exact : atIdx q11EdgeS004G013082E0AtanReduced = q11EdgeS004G013082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G013082E0AtanReduced = N3.frac (3899814456050000000000) (11944880203302728517049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11944880203302728517049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11944880203302728517048 rfl
  have hInt12 : (1 : Int) * 11944880203302728517049 ≤ (3899814456050000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19253635445097271482951 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (11944880203302728517049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11944880203302728517048 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3899814456050000000000 : Int) * 8 < (3 : Int) * 11944880203302728517049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4636124961508185551146 rfl
  have hBridge25 : q11EdgeS004G013082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082E0AtanIndex]
theorem q11EdgeS004G013082E0AtanRatio_exact : (q11EdgeS004G013082E0AtanReduced - (q11EdgeS004G013082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082E0AtanReduced * ((q11EdgeS004G013082E0AtanIndex : Rat) / 4)) = q11EdgeS004G013082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G013082E0AtanReduced = N3.frac (3899814456050000000000) (11944880203302728517049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47779520813210914068196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3899814456050000000000 : Int) * 4 - (1 : Int) * 11944880203302728517049) * (47779520813210914068196 : Int) = (3654377620897271482951 : Int) * 11944880203302728517049 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082E0AtanReduced - ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (3654377620897271482951) (47779520813210914068196) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3899814456050000000000 : Int) * (1 : Int) * (11944880203302728517049 : Int) = (974953614012500000000 : Int) * 11944880203302728517049 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082E0AtanReduced * ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (974953614012500000000) (11944880203302728517049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11944880203302728517049 + (974953614012500000000 : Int) * 1) * (11944880203302728517049 : Int) = (12919833817315228517049 : Int) * 1 * 11944880203302728517049 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082E0AtanReduced * ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12919833817315228517049) (11944880203302728517049) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (47779520813210914068196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11944880203302728517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51679335269260914068196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12919833817315228517049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3654377620897271482951 : Int) * 11944880203302728517049 * (51679335269260914068196 : Int) = (3654377620897271482951 : Int) * 47779520813210914068196 * (12919833817315228517049 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082E0AtanReduced - ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082E0AtanReduced * ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3654377620897271482951) (51679335269260914068196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082E0AtanRatio = N3.frac (3654377620897271482951) (51679335269260914068196) := rfl
  have hInt35 : (51679335269260914068196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51679335269260914068196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3654377620897271482951 : Int) * 51679335269260914068196 = (3654377620897271482951 : Int) * 51679335269260914068196 := rfl
  have hBridge38 : ((q11EdgeS004G013082E0AtanReduced - ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082E0AtanReduced * ((q11EdgeS004G013082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082E0AtanDown_exact : rdn q11EdgeS004G013082E0AtanRatio = q11EdgeS004G013082E0AtanDown := by
  have hBridge1 : q11EdgeS004G013082E0AtanRatio = N3.frac (3654377620897271482951) (51679335269260914068196) := rfl
  have hInt2 : 0 < (51679335269260914068196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (77749271841 : Int) * 51679335269260914068196 ≤ (3654377620897271482951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48999462852127425578140 rfl
  have hInt4 : (3654377620897271482951 : Int) * 1099511627776 < ((77749271841 : Int)+1) * 51679335269260914068196 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2679872417133488490055 rfl
  have hBridge5 : (rdn q11EdgeS004G013082E0AtanRatio) = N3.frac (77749271841) 1099511627776 := root129_rdn_cert (77749271841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77749271841 : Int) * 1099511627776 = (77749271841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082E0AtanRatio) = q11EdgeS004G013082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082E0AtanUp_exact : rup q11EdgeS004G013082E0AtanRatio = q11EdgeS004G013082E0AtanUp := by
  have hBridge1 : q11EdgeS004G013082E0AtanRatio = N3.frac (3654377620897271482951) (51679335269260914068196) := rfl
  have hInt2 : 0 < (51679335269260914068196 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((77749271842 : Int)-1) * 51679335269260914068196 < (3654377620897271482951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48999462852127425578139 rfl
  have hInt4 : (3654377620897271482951 : Int) * 1099511627776 ≤ (77749271842 : Int) * 51679335269260914068196 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2679872417133488490056 rfl
  have hBridge5 : (rup q11EdgeS004G013082E0AtanRatio) = N3.frac (77749271842) 1099511627776 := root129_rup_cert (77749271842 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082E0AtanUp = N3.frac (38874635921) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (77749271842 : Int) * 549755813888 = (38874635921 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082E0AtanRatio) = q11EdgeS004G013082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082E0AtanH0 : Rat := ((992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G013082E0AtanH1 : Rat := ((819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G013082E0AtanH2 : Rat := ((135563197322498209464425672450960814663027420546157770710491798566257125277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G013082E0AtanH3 : Rat := ((16014250696691057843208815669695871283855762773895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G013082E0AtanH4 : Rat := ((13243779472314669482004407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G013082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082E0AtanP1 : Rat := ((6044949271805715529281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G013082E0AtanP2 : Rat := ((36541411698704450444370297722426561968376961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G013082E0AtanP3 : Rat := ((220890980038836322225648438863011456197957101650149419316641295041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G013082E0AtanP4 : Rat := ((1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G013082E0AtanP5 : Rat := ((8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G013082E0AtanP6 : Rat := ((48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G013082E0AtanH6_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 6 0 = q11EdgeS004G013082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082E0AtanH5_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 5 1 = q11EdgeS004G013082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6044949271805715529281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH6)) = q11EdgeS004G013082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 5 0 q11EdgeS004G013082E0AtanH6 q11EdgeS004G013082E0AtanH5 q11EdgeS004G013082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c72ef1f60ab6194d : q11EdgeS004G013082E0AtanH4 = N3.frac (13243779472314669482004407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanH4_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 4 2 = q11EdgeS004G013082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH4 = N3.frac (13243779472314669482004407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c72ef1f60ab6194d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6044949271805715529281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6044949271805715529281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH5) = N3.frac (-6044949271805715529281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6044949271805715529281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13243779472314669482004407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH5)) = N3.frac (13243779472314669482004407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13243779472314669482004407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13243779472314669482004407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH5)) = q11EdgeS004G013082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 4 1 q11EdgeS004G013082E0AtanH5 q11EdgeS004G013082E0AtanH4 q11EdgeS004G013082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_33de48ba37544de0 : q11EdgeS004G013082E0AtanH3 = N3.frac (16014250696691057843208815669695871283855762773895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanH3_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 3 3 = q11EdgeS004G013082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH3 = N3.frac (16014250696691057843208815669695871283855762773895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33de48ba37544de0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH4 = N3.frac (13243779472314669482004407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c72ef1f60ab6194d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6044949271805715529281 : Int) * (13243779472314669482004407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8895330564124893861673927169034561765642171263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH4) = N3.frac (-8895330564124893861673927169034561765642171263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8895330564124893861673927169034561765642171263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16014250696691057843208815669695871283855762773895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH4)) = N3.frac (16014250696691057843208815669695871283855762773895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16014250696691057843208815669695871283855762773895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16014250696691057843208815669695871283855762773895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH4)) = q11EdgeS004G013082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 3 2 q11EdgeS004G013082E0AtanH4 q11EdgeS004G013082E0AtanH3 q11EdgeS004G013082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eb69569a8bf1b3ca : q11EdgeS004G013082E0AtanH2 = N3.frac (135563197322498209464425672450960814663027420546157770710491798566257125277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanH2_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 2 4 = q11EdgeS004G013082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH2 = N3.frac (135563197322498209464425672450960814663027420546157770710491798566257125277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb69569a8bf1b3ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH3 = N3.frac (16014250696691057843208815669695871283855762773895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_33de48ba37544de0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6044949271805715529281 : Int) * (16014250696691057843208815669695871283855762773895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-96805333087476782697647021248782211137767902652977812974375786654919495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH3) = N3.frac (-96805333087476782697647021248782211137767902652977812974375786654919495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-96805333087476782697647021248782211137767902652977812974375786654919495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135563197322498209464425672450960814663027420546157770710491798566257125277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH3)) = N3.frac (135563197322498209464425672450960814663027420546157770710491798566257125277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135563197322498209464425672450960814663027420546157770710491798566257125277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135563197322498209464425672450960814663027420546157770710491798566257125277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH3)) = q11EdgeS004G013082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 2 3 q11EdgeS004G013082E0AtanH3 q11EdgeS004G013082E0AtanH2 q11EdgeS004G013082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_654798b04f704685 : q11EdgeS004G013082E0AtanH1 = N3.frac (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanH1_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 1 5 = q11EdgeS004G013082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH1 = N3.frac (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654798b04f704685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH2 = N3.frac (135563197322498209464425672450960814663027420546157770710491798566257125277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_eb69569a8bf1b3ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6044949271805715529281 : Int) * (135563197322498209464425672450960814663027420546157770710491798566257125277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-819472650938290076482506556003924894066343949786718921714536232113509793543378319706695578735837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH2) = N3.frac (-819472650938290076482506556003924894066343949786718921714536232113509793543378319706695578735837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-819472650938290076482506556003924894066343949786718921714536232113509793543378319706695578735837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH2)) = N3.frac (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH2)) = q11EdgeS004G013082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 1 4 q11EdgeS004G013082E0AtanH2 q11EdgeS004G013082E0AtanH1 q11EdgeS004G013082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b138748dd42d715 : q11EdgeS004G013082E0AtanH0 = N3.frac (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanH0_exact : hsum (-q11EdgeS004G013082E0AtanDown ^ 2) 0 6 = q11EdgeS004G013082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge8 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (-6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E0AtanH0 = N3.frac (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b138748dd42d715
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E0AtanH1 = N3.frac (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_654798b04f704685
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6044949271805715529281 : Int) * (819896590876735511492635837207265789439842209257951159664467410315214065044916476799720316734374249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1652077766658770332243719198155424450562284789882082693236240451151638413524437512716946060596823043054709262839790628323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH1) = N3.frac (-1652077766658770332243719198155424450562284789882082693236240451151638413524437512716946060596823043054709262839790628323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1652077766658770332243719198155424450562284789882082693236240451151638413524437512716946060596823043054709262839790628323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH1)) = N3.frac (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082E0AtanDown ^ 2)) * q11EdgeS004G013082E0AtanH1)) = q11EdgeS004G013082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E0AtanDown ^ 2) 0 5 q11EdgeS004G013082E0AtanH1 q11EdgeS004G013082E0AtanH0 q11EdgeS004G013082E0AtanH1_exact hBridge33
theorem q11EdgeS004G013082E0AtanP0_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5f72493b74ecec2 : q11EdgeS004G013082E0AtanP1 = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP1_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP1 = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f72493b74ecec2
  have hBridge2 : q11EdgeS004G013082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP0 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6044949271805715529281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6044949271805715529281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP0 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 0 q11EdgeS004G013082E0AtanP0 q11EdgeS004G013082E0AtanP1 q11EdgeS004G013082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_609abb4abf46af88 : q11EdgeS004G013082E0AtanP2 = N3.frac (36541411698704450444370297722426561968376961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP2_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP2 = N3.frac (36541411698704450444370297722426561968376961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_609abb4abf46af88
  have hBridge2 : q11EdgeS004G013082E0AtanP1 = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e5f72493b74ecec2
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6044949271805715529281 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36541411698704450444370297722426561968376961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP1 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (36541411698704450444370297722426561968376961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36541411698704450444370297722426561968376961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36541411698704450444370297722426561968376961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP1 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 1 q11EdgeS004G013082E0AtanP1 q11EdgeS004G013082E0AtanP2 q11EdgeS004G013082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb6eb7dd8a64f8d3 : q11EdgeS004G013082E0AtanP3 = N3.frac (220890980038836322225648438863011456197957101650149419316641295041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP3_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP3 = N3.frac (220890980038836322225648438863011456197957101650149419316641295041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb6eb7dd8a64f8d3
  have hBridge2 : q11EdgeS004G013082E0AtanP2 = N3.frac (36541411698704450444370297722426561968376961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_609abb4abf46af88
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36541411698704450444370297722426561968376961 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (220890980038836322225648438863011456197957101650149419316641295041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP2 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (220890980038836322225648438863011456197957101650149419316641295041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220890980038836322225648438863011456197957101650149419316641295041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (220890980038836322225648438863011456197957101650149419316641295041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP2 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 2 q11EdgeS004G013082E0AtanP2 q11EdgeS004G013082E0AtanP3 q11EdgeS004G013082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a267c97f468fc9f6 : q11EdgeS004G013082E0AtanP4 = N3.frac (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP4_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP4 = N3.frac (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a267c97f468fc9f6
  have hBridge2 : q11EdgeS004G013082E0AtanP3 = N3.frac (220890980038836322225648438863011456197957101650149419316641295041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb6eb7dd8a64f8d3
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220890980038836322225648438863011456197957101650149419316641295041 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP3 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP3 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 3 q11EdgeS004G013082E0AtanP3 q11EdgeS004G013082E0AtanP4 q11EdgeS004G013082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71a52201ae9081d1 : q11EdgeS004G013082E0AtanP5 = N3.frac (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP5_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP5 = N3.frac (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71a52201ae9081d1
  have hBridge2 : q11EdgeS004G013082E0AtanP4 = N3.frac (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a267c97f468fc9f6
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1335274768934214470621644441304614966840431858593447183406186972504031311476180595595521 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP4 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP4 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 4 q11EdgeS004G013082E0AtanP4 q11EdgeS004G013082E0AtanP5 q11EdgeS004G013082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_634512bd5a3ccdc1 : q11EdgeS004G013082E0AtanP6 = N3.frac (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanP6_exact : (q11EdgeS004G013082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G013082E0AtanP6 = N3.frac (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_634512bd5a3ccdc1
  have hBridge2 : q11EdgeS004G013082E0AtanP5 = N3.frac (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_71a52201ae9081d1
  have hBridge3 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (77749271841 : Int) * (77749271841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6044949271805715529281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E0AtanDown ^ 2) = (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanDown) := pow_two q11EdgeS004G013082E0AtanDown
  have hBridge10 : (q11EdgeS004G013082E0AtanDown ^ 2) = N3.frac (6044949271805715529281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8071668242129424828329356070752422008858097123085386455925467081904375737830244407241717897819778019907950401 : Int) * (6044949271805715529281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E0AtanP5 * (q11EdgeS004G013082E0AtanDown ^ 2)) = N3.frac (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E0AtanP5 * (q11EdgeS004G013082E0AtanDown ^ 2)) = q11EdgeS004G013082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E0AtanDown ^ 2) 5 q11EdgeS004G013082E0AtanP5 q11EdgeS004G013082E0AtanP6 q11EdgeS004G013082E0AtanP5_exact hBridge19
def q11EdgeS004G013082E0AtanSeries : QI := ⟨((1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311 : Rat) / (5005 * 2 ^ 520)), ((1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G013082E0AtanShifted : QI := ⟨((517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711 : Rat) / (477313995361328125 * 2 ^ 520)), ((517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G013082E0AtanPositive : QI := ⟨((2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G013082E0AtanValue : QI := ⟨((690065933625 : Rat) / 549755813888), ((345032966813 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b5be780552837d05 : q11EdgeS004G013082E0AtanSeries.lo = N3.frac (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73d358f1d57e6611 : q11EdgeS004G013082E0AtanSeries.hi = N3.frac (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanSeries_exact : atser q11EdgeS004G013082E0AtanRatio = q11EdgeS004G013082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082E0AtanRatio q11EdgeS004G013082E0AtanDown q11EdgeS004G013082E0AtanUp q11EdgeS004G013082E0AtanH0 q11EdgeS004G013082E0AtanP6 q11EdgeS004G013082E0AtanSeries
    q11EdgeS004G013082E0AtanDown_exact q11EdgeS004G013082E0AtanUp_exact q11EdgeS004G013082E0AtanH0_exact q11EdgeS004G013082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0AtanDown = N3.frac (77749271841) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G013082E0AtanUp = N3.frac (38874635921) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G013082E0AtanH0 = N3.frac (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4b138748dd42d715
  have hBridge7 : q11EdgeS004G013082E0AtanP6 = N3.frac (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_634512bd5a3ccdc1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (77749271841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77749271841 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G013082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (77749271841 : Int) * (992514125296801036685285162023004147166374445449368969746567611816997696062959422419696514952256242059768011946667994321437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (77167250533733318608934849626730278933508816613638613430735990127845917815669727584661334333743291700194000930237625484671649646755517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) = N3.frac (77167250533733318608934849626730278933508816613638613430735990127845917815669727584661334333743291700194000930237625484671649646755517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (77749271841 : Int) * (48792825062517586553546789515855767533467307929421979121449171419184769896690749726343439994323670476169941386889172083241611191681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) = N3.frac (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat)) = N3.frac (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((77167250533733318608934849626730278933508816613638613430735990127845917815669727584661334333743291700194000930237625484671649646755517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) - ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat))) = N3.frac (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((77167250533733318608934849626730278933508816613638613430735990127845917815669727584661334333743291700194000930237625484671649646755517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3793606619676037656794955640781078849707251789491084296713777982534404437304842586783572475045742552792642685402282793639380309024834026754721 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212763260785714237416789102564151077253569413816161494675438842811609347450396712245928044336419833978230715868606870950553146109175638499594360270902666216481 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) + ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat))) = N3.frac (1212763260785714237416789102564151077253569413816161494675438842811609347450396712245928044336419833978230715868606870950553146109175638499594360270902666216481) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((38874635921 : Int) * 1099511627776 - (77749271841 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G013082E0AtanUp - q11EdgeS004G013082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1212763260785714237416789102564151077253569413816161494675438842811609347450396712245928044336419833978230715868606870950553146109175638499594360270902666216481 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) + ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G013082E0AtanUp - q11EdgeS004G013082E0AtanDown)) = N3.frac (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G013082E0AtanSeries.lo = N3.frac (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5be780552837d05
  have hBridge52 : q11EdgeS004G013082E0AtanSeries.hi = N3.frac (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d358f1d57e6611
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) - ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat))) = q11EdgeS004G013082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanH0) + ((q11EdgeS004G013082E0AtanDown * q11EdgeS004G013082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G013082E0AtanUp - q11EdgeS004G013082E0AtanDown)) = q11EdgeS004G013082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_826103cac7efc254 : q11EdgeS004G013082E0AtanShifted.lo = N3.frac (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_079b7f7aa0fa9e5f : q11EdgeS004G013082E0AtanShifted.hi = N3.frac (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanShifted_exact : atanS q11EdgeS004G013082E0AtanReduced = q11EdgeS004G013082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082E0AtanReduced q11EdgeS004G013082E0AtanRatio q11EdgeS004G013082E0AtanIndex q11EdgeS004G013082E0AtanSeries q11EdgeS004G013082E0AtanShifted
    q11EdgeS004G013082E0AtanIndex_exact q11EdgeS004G013082E0AtanRatio_exact q11EdgeS004G013082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082E0AtanSeries.lo = N3.frac (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5be780552837d05
  have hBridge9 : q11EdgeS004G013082E0AtanSeries.hi = N3.frac (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73d358f1d57e6611
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1212763260785711316339691952015155345137726012385447220091560934676700877841350160754511319607628010627424930646841220615685386351424536176756411148702065081311 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082E0AtanSeries.lo) = N3.frac (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1212763260801338588911120643682215971388684211176433228379477023421659428033321697798720971265121966024063493184261804740815786256767355617869198138860648547361 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082E0AtanSeries.hi) = N3.frac (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082E0AtanShifted.lo = N3.frac (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826103cac7efc254
  have hBridge21 : q11EdgeS004G013082E0AtanShifted.hi = N3.frac (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_079b7f7aa0fa9e5f
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082E0AtanSeries.lo) = q11EdgeS004G013082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082E0AtanSeries.hi) = q11EdgeS004G013082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b40a315fe294c26c : q11EdgeS004G013082E0AtanPositive.lo = N3.frac (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f99bfe805e95e8a6 : q11EdgeS004G013082E0AtanPositive.hi = N3.frac (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G013082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E0AtanPositive_exact : atanP q11EdgeS004G013082E0AtanMagnitude = q11EdgeS004G013082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082E0AtanMagnitude q11EdgeS004G013082E0AtanReduced q11EdgeS004G013082E0AtanShifted q11EdgeS004G013082E0AtanPositive
    q11EdgeS004G013082E0AtanReduced_exact q11EdgeS004G013082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0AtanMagnitude = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (1 : Int) * 3899814456050000000000 < (11944880203302728517049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8045065747252728517048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G013082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G013082E0AtanShifted.lo = N3.frac (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_826103cac7efc254
  have hBridge24 : q11EdgeS004G013082E0AtanShifted.hi = N3.frac (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_079b7f7aa0fa9e5f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (517014500305455346003944566140026918671794484184350008093839118603054434375104906243491099817086851424769934618634438832977695661545535279922869325157706584998937594186080337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082E0AtanShifted.hi) = N3.frac (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (517014500303965013151982762326472695813895522898721843674631582628344371035300178054267496063958873678043710335517987171601527606596997345086616870390749753225948987580833711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082E0AtanShifted.lo) = N3.frac (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G013082E0AtanPositive.lo = N3.frac (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b40a315fe294c26c
  have hBridge46 : q11EdgeS004G013082E0AtanPositive.hi = N3.frac (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99bfe805e95e8a6
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G013082E0AtanShifted.hi) = q11EdgeS004G013082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G013082E0AtanShifted.lo) = q11EdgeS004G013082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G013082E0AtanValue_exact : atanI q11EdgeS004G013082E0AtanArgument = q11EdgeS004G013082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082E0AtanArgument q11EdgeS004G013082E0AtanMagnitude q11EdgeS004G013082E0AtanPositive q11EdgeS004G013082E0AtanValue
    q11EdgeS004G013082E0AtanMagnitude_exact q11EdgeS004G013082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0AtanArgument = N3.frac (11944880203302728517049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (11944880203302728517049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11944880203302728517049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082E0AtanPositive.lo = N3.frac (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b40a315fe294c26c
  have hBridge10 : q11EdgeS004G013082E0AtanPositive.hi = N3.frac (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99bfe805e95e8a6
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1380131867250 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1590323298364748788764926352031494783148678564037066983328989805892899855798751444483899040006997199055499208364864843756353647303713061059454624369036267030328577462766665728 rfl
  have hInt13 : (2056471386190155423993051948067239576542586939585864053893692251027236360534306388490798449927345076518194157158904793879269994945091364209755327561355064986499386820496809903 : Int) * 1099511627776 < ((1380131867250 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48008700887270217176675091230718592535750780007486943807397523839215109301788170235177641202117831598519577040978971783759589597502578163736303689446420969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G013082E0AtanPositive.lo) = N3.frac (1380131867250) 1099511627776 := root129_rdn_cert (1380131867250 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1380131867252 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1590629608108126545516972053683133162352213636683490206552580088025257252381588170511706739126657138537298359338092777654347999082253723035855801128591125379257458715938258943 rfl
  have hInt17 : (2056471386191645756853205411877053894430193908087803285191321933722169193509793053328682628505975752338515764848066820693916256927069121222292146200628100014388330067394469969 : Int) * 1099511627776 ≤ (1380131867252 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47702391143892460424629389579080213332215707361063720583807241706857712718951444207369942082457892116720426067751037885765237818961916187335126929891562620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G013082E0AtanPositive.hi) = N3.frac (1380131867252) 1099511627776 := root129_rup_cert (1380131867252 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082E0AtanValue.lo = N3.frac (690065933625) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G013082E0AtanValue.hi = N3.frac (345032966813) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1380131867250 : Int) * 549755813888 = (690065933625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082E0AtanPositive.lo) = q11EdgeS004G013082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1380131867252 : Int) * 274877906944 = (345032966813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082E0AtanPositive.hi) = q11EdgeS004G013082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082E0 : EV := ⟨⟨((260742146267 : Rat) / 549755813888), ((521484292543 : Rat) / 1099511627776)⟩, ⟨((892530676033 : Rat) / 1099511627776), ((223132669009 : Rat) / 274877906944)⟩, ⟨((690065933625 : Rat) / 549755813888), ((345032966813 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G013082E0AtU_exact : edge q11EdgeS004G013082E0U q11EdgeS004G013082Y = q11EdgeS004G013082E0 := by
  refine q11Edge082_exact q11EdgeS004G013082E0U q11EdgeS004G013082Y q11EdgeS004G013082E0LogArgument q11EdgeS004G013082E0AtanArgument q11EdgeS004G013082E0LogValue q11EdgeS004G013082E0AtanValue q11EdgeS004G013082E0
    q11EdgeS004G013082E0LogArgument_exact q11EdgeS004G013082E0AtanArgument_exact q11EdgeS004G013082E0LogValue_exact q11EdgeS004G013082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E0U = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (11944880203302728517049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11944880203302728517049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082E0LogValue.lo = N3.frac (892530676033) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G013082E0LogValue.hi = N3.frac (223132669009) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (892530676033 : Int) * (1099511627776 : Int) = (892530676033 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) = N3.frac (892530676033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (223132669009 : Int) * (274877906944 : Int) = (223132669009 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) = N3.frac (223132669009) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082E0AtanValue.lo = N3.frac (690065933625) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G013082E0AtanValue.hi = N3.frac (345032966813) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((892530676033 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-206980951743 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) - (1 : Rat)) = N3.frac (-206980951743) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11944880203302728517049 : Int) * (-206980951743 : Int) * (6135302676018023681206654074880000 : Int) = (-2472362672935718080407549021766407 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) - (1 : Rat))) = N3.frac (-2472362672935718080407549021766407) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (690065933625 : Int) * (4793205215639081000942698496 : Int) = (4204889224341273093251953125 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.lo) = N3.frac (4204889224341273093251953125) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6135302676018023681206654074880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2472362672935718080407549021766407 : Int) * 4793205215639081000942698496 + (4204889224341273093251953125 : Int) * 6135302676018023681206654074880000) * (6135302676018023681206654074880000 : Int) = (2909895534221111478954950978233593 : Int) * 6135302676018023681206654074880000 * 4793205215639081000942698496 := rfl
  have hBridge57 : ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.lo)) = N3.frac (2909895534221111478954950978233593) (6135302676018023681206654074880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((223132669009 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-51745237935 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) - (1 : Rat)) = N3.frac (-51745237935) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11944880203302728517049 : Int) * (-51745237935 : Int) * (306765133800901184060332703744000 : Int) = (-123618133644994171989882041810763 : Int) * 5580025277611661005000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) - (1 : Rat))) = N3.frac (-123618133644994171989882041810763) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2396602607819540500471349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (345032966813 : Int) * (2396602607819540500471349248 : Int) = (2102444612173683276669765625 : Int) * 1116005055522332201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.hi) = N3.frac (2102444612173683276669765625) (2396602607819540500471349248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2396602607819540500471349248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (306765133800901184060332703744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-123618133644994171989882041810763 : Int) * 2396602607819540500471349248 + (2102444612173683276669765625 : Int) * 306765133800901184060332703744000) * (306765133800901184060332703744000 : Int) = (145494776713237287423847958189237 : Int) * 306765133800901184060332703744000 * 2396602607819540500471349248 := rfl
  have hBridge77 : ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.hi)) = N3.frac (145494776713237287423847958189237) (306765133800901184060332703744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6135302676018023681206654074880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (521484292534 : Int) * 6135302676018023681206654074880000 ≤ (2909895534221111478954950978233593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4351306902806565759836323649159168 rfl
  have hInt80 : (2909895534221111478954950978233593 : Int) * 1099511627776 < ((521484292534 : Int)+1) * 6135302676018023681206654074880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1783995773211457921370330425720831 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.lo))) = N3.frac (521484292534) 1099511627776 := root129_rdn_cert (521484292534 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (306765133800901184060332703744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((521484292543 : Int)-1) * 306765133800901184060332703744000 < (145494776713237287423847958189237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162263610181115093096048636198911 rfl
  have hInt84 : (145494776713237287423847958189237 : Int) * 1099511627776 ≤ (521484292543 : Int) * 306765133800901184060332703744000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144501523619786090964284067545088 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.hi))) = N3.frac (521484292543) 1099511627776 := root129_rup_cert (521484292543 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082E0.g.lo = N3.frac (260742146267) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (521484292534 : Int) * 549755813888 = (260742146267 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.lo))) = q11EdgeS004G013082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082E0.g.hi = N3.frac (521484292543) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (521484292543 : Int) * 1099511627776 = (521484292543 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E0AtanValue.hi))) = q11EdgeS004G013082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082E0.l.lo = N3.frac (892530676033) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (892530676033 : Int) * 1099511627776 = (892530676033 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.lo) = q11EdgeS004G013082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082E0.l.hi = N3.frac (223132669009) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (223132669009 : Int) * 274877906944 = (223132669009 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E0LogValue.hi) = q11EdgeS004G013082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082E0.a.lo = N3.frac (690065933625) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (690065933625 : Int) * 549755813888 = (690065933625 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G013082E0AtanValue.lo = q11EdgeS004G013082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082E0.a.hi = N3.frac (345032966813) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (345032966813 : Int) * 274877906944 = (345032966813 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G013082E0AtanValue.hi = q11EdgeS004G013082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082E0_exact : edge (q11EdgeS004G013082X) q11EdgeS004G013082Y = q11EdgeS004G013082E0 := by
  rw [q11EdgeS004G013082E0U_exact]
  exact q11EdgeS004G013082E0AtU_exact

end Li2Lean.P0.Q11Data
end
