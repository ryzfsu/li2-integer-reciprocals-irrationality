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
def q11EdgeS004G013082E2U : Rat := ((784829648079406507049 : Rat) / 5580025277611661005000)
def q11EdgeS004G013082E2LogArgument : Rat := ((15824510368121002447561157770865722886688401 : Rat) / 31136682098785094467084575955037610025000000)
def q11EdgeS004G013082E2AtanArgument : Rat := ((784829648079406507049 : Rat) / 3899814456050000000000)
theorem q11EdgeS004G013082E2U_exact : q11EdgeS004G013082X - 2 = q11EdgeS004G013082E2U := by
  have hBridge1 : q11EdgeS004G013082X = N3.frac (11944880203302728517049) (5580025277611661005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11944880203302728517049 : Int) * 1 - (2 : Int) * 5580025277611661005000) * (5580025277611661005000 : Int) = (784829648079406507049 : Int) * 5580025277611661005000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082X - (2 : Rat)) = N3.frac (784829648079406507049) (5580025277611661005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G013082E2U = N3.frac (784829648079406507049) (5580025277611661005000) := rfl
  have hInt9 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (784829648079406507049 : Int) * 5580025277611661005000 = (784829648079406507049 : Int) * 5580025277611661005000 := rfl
  have hBridge12 : (q11EdgeS004G013082X - (2 : Rat)) = q11EdgeS004G013082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G013082E2LogArgument_exact : q11EdgeS004G013082E2U ^ 2 + q11EdgeS004G013082Y ^ 2 = q11EdgeS004G013082E2LogArgument := by
  have hBridge1 : q11EdgeS004G013082E2U = N3.frac (784829648079406507049) (5580025277611661005000) := rfl
  have hInt2 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (784829648079406507049 : Int) * (784829648079406507049 : Int) * (31136682098785094467084575955037610025000000 : Int) = (615957576504445065958657770865722886688401 : Int) * 5580025277611661005000 * 5580025277611661005000 := rfl
  have hBridge6 : (q11EdgeS004G013082E2U * q11EdgeS004G013082E2U) = N3.frac (615957576504445065958657770865722886688401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2U ^ 2) = (q11EdgeS004G013082E2U * q11EdgeS004G013082E2U) := pow_two q11EdgeS004G013082E2U
  have hBridge8 : (q11EdgeS004G013082E2U ^ 2) = N3.frac (615957576504445065958657770865722886688401) (31136682098785094467084575955037610025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((615957576504445065958657770865722886688401 : Int) * 1245467283951403778683383038201504401 + (608342111664662295264100000000000000 : Int) * 31136682098785094467084575955037610025000000) * (31136682098785094467084575955037610025000000 : Int) = (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 * 1245467283951403778683383038201504401 := rfl
  have hBridge21 : ((q11EdgeS004G013082E2U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G013082E2LogArgument = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := rfl
  have hInt23 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 = (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 := rfl
  have hBridge26 : ((q11EdgeS004G013082E2U ^ 2) + (q11EdgeS004G013082Y ^ 2)) = q11EdgeS004G013082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G013082E2AtanArgument_exact : q11EdgeS004G013082E2U / q11EdgeS004G013082Y = q11EdgeS004G013082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G013082E2U = N3.frac (784829648079406507049) (5580025277611661005000) := rfl
  have hBridge2 : q11EdgeS004G013082Y = N3.frac (779962891210000000) (1116005055522332201) := rfl
  have hInt3 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (779962891210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (784829648079406507049 : Int) * 1116005055522332201 * (3899814456050000000000 : Int) = (784829648079406507049 : Int) * 5580025277611661005000 * (779962891210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G013082E2U / q11EdgeS004G013082Y) = N3.frac (784829648079406507049) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G013082E2AtanArgument = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hInt10 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (784829648079406507049 : Int) * 3899814456050000000000 = (784829648079406507049 : Int) * 3899814456050000000000 := rfl
  have hBridge13 : (q11EdgeS004G013082E2U / q11EdgeS004G013082Y) = q11EdgeS004G013082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G013082E2LogK : Int := -1
def q11EdgeS004G013082E2LogDown : Rat := ((279400886363 : Rat) / 274877906944)
def q11EdgeS004G013082E2LogUp : Rat := ((1117603545453 : Rat) / 1099511627776)
def q11EdgeS004G013082E2LogY : Rat := ((4522979419 : Rat) / 554278793307)
theorem q11EdgeS004G013082E2LogK_exact : logRed q11EdgeS004G013082E2LogArgument = q11EdgeS004G013082E2LogK := by
  have hBridge1 : q11EdgeS004G013082E2LogArgument = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := rfl
  have hInt2 : (31136682098785094467084575955037610025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8991509245623174767069862290860288353871601 : Int) * 15824510368121002447561157770865722886688401 + (-4569730031960327996807360033774002738777362 : Int) * 31136682098785094467084575955037610025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G013082E2LogArgument.num = (15824510368121002447561157770865722886688401 : Int) ∧ q11EdgeS004G013082E2LogArgument.den = (31136682098785094467084575955037610025000000 : Nat) := N3.canonical hInt2 (8991509245623174767069862290860288353871601) (-4569730031960327996807360033774002738777362) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15824510368121002447561157770865722886688401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15824510368121002447561157770865722886688401 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15824510368121002447561157770865722886688401 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31136682098785094467084575955037610025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31136682098785094467084575955037610025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31136682098785094467084575955037610025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt12 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15824510368121002447561157770865722886688401 : Int) * 2 * (15568341049392547233542287977518805012500000 : Int) = (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G013082E2LogArgument / pow2z (-1 : Int)) = N3.frac (15824510368121002447561157770865722886688401) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (15568341049392547233542287977518805012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15568341049392547233542287977518805012499999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (15824510368121002447561157770865722886688401 : Int) * 3 ≤ (4 : Int) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14799833093207181591485678597478051389934797 rfl
  have hBridge43 : (q11EdgeS004G013082E2LogArgument / pow2z (-1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (15568341049392547233542287977518805012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15568341049392547233542287977518805012499999 rfl
  have hInt46 : (2 : Int) * 15568341049392547233542287977518805012500000 ≤ (15824510368121002447561157770865722886688401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16336849005577912875598897357559558635065203 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G013082E2LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (143 : Int) - 144 = -1 := rfl
  have he : (Nat.log2 q11EdgeS004G013082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G013082E2LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15824510368121002447561157770865722886688401 : Int) - (Nat.log2 31136682098785094467084575955037610025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS004G013082E2LogArgument (-1) he hBridge43 hBridge47
theorem q11EdgeS004G013082E2LogDown_exact : rdn (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK) = q11EdgeS004G013082E2LogDown := by
  have hInt1 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt2 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge3 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge3]
  have hBridge6 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge5
  have hBridge7 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS004G013082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G013082E2LogK]
  have hBridge9 : pow2z q11EdgeS004G013082E2LogK = N3.frac (1) (2) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G013082E2LogArgument = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := rfl
  have hInt11 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15824510368121002447561157770865722886688401 : Int) * 2 * (15568341049392547233542287977518805012500000 : Int) = (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK) = N3.frac (15824510368121002447561157770865722886688401) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (15568341049392547233542287977518805012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1117603545452 : Int) * 15568341049392547233542287977518805012500000 ≤ (15824510368121002447561157770865722886688401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3891340538613361308711647893432207458626176 rfl
  have hInt19 : (15824510368121002447561157770865722886688401 : Int) * 1099511627776 < ((1117603545452 : Int)+1) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11677000510779185924830640084086597553873823 rfl
  have hBridge20 : (rdn (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK)) = N3.frac (1117603545452) 1099511627776 := root129_rdn_cert (1117603545452 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G013082E2LogDown = N3.frac (279400886363) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1117603545452 : Int) * 274877906944 = (279400886363 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK)) = q11EdgeS004G013082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS004G013082E2LogUp_exact : rup (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK) = q11EdgeS004G013082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-1 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-(-1 : Int)).toNat = 1 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 1 = 2 := rfl
  have hBridge12 : (2 : Rat) ^ 1 = 2 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-1 : Int) = ((1 : Rat) / (2 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS004G013082E2LogK = pow2z (-1 : Int) := by simp only [q11EdgeS004G013082E2LogK]
  have hBridge16 : pow2z q11EdgeS004G013082E2LogK = N3.frac (1) (2) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS004G013082E2LogArgument = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := rfl
  have hInt18 : (31136682098785094467084575955037610025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15568341049392547233542287977518805012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15824510368121002447561157770865722886688401 : Int) * 2 * (15568341049392547233542287977518805012500000 : Int) = (15824510368121002447561157770865722886688401 : Int) * 31136682098785094467084575955037610025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK) = N3.frac (15824510368121002447561157770865722886688401) (15568341049392547233542287977518805012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (15568341049392547233542287977518805012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1117603545453 : Int)-1) * 15568341049392547233542287977518805012500000 < (15824510368121002447561157770865722886688401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3891340538613361308711647893432207458626175 rfl
  have hInt26 : (15824510368121002447561157770865722886688401 : Int) * 1099511627776 ≤ (1117603545453 : Int) * 15568341049392547233542287977518805012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11677000510779185924830640084086597553873824 rfl
  have hBridge27 : (rup (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK)) = N3.frac (1117603545453) 1099511627776 := root129_rup_cert (1117603545453 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS004G013082E2LogUp = N3.frac (1117603545453) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1117603545453 : Int) * 1099511627776 = (1117603545453 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS004G013082E2LogArgument / pow2z q11EdgeS004G013082E2LogK)) = q11EdgeS004G013082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS004G013082E2LogY_exact : logCoordinate q11EdgeS004G013082E2LogDown = q11EdgeS004G013082E2LogY := by
  have hBridge1 : q11EdgeS004G013082E2LogDown = N3.frac (279400886363) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((279400886363 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (4522979419 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G013082E2LogDown - (1 : Rat)) = N3.frac (4522979419) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((279400886363 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (554278793307 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G013082E2LogDown + (1 : Rat)) = N3.frac (554278793307) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4522979419 : Int) * 274877906944 * (554278793307 : Int) = (4522979419 : Int) * 274877906944 * (554278793307 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G013082E2LogDown - (1 : Rat)) / (q11EdgeS004G013082E2LogDown + (1 : Rat))) = N3.frac (4522979419) (554278793307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G013082E2LogDown = ((q11EdgeS004G013082E2LogDown - (1 : Rat)) / (q11EdgeS004G013082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G013082E2LogDown = N3.frac (4522979419) (554278793307) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt23 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4522979419 : Int) * 554278793307 = (4522979419 : Int) * 554278793307 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G013082E2LogDown = q11EdgeS004G013082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G013082E2LogH0 : Rat := ((16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436 : Rat) / 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855)
def q11EdgeS004G013082E2LogH1 : Rat := ((18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821 : Rat) / 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895)
def q11EdgeS004G013082E2LogH2 : Rat := ((35443810775295537665284408077246914149963558360965126996901767610792096 : Rat) / 177210624859828790662250148360246697781772895736856377562440895767604855)
def q11EdgeS004G013082E2LogH3 : Rat := ((115368094571990723270924672115690477005896362575 : Rat) / 807534837273064106288484251790961396974530154453)
def q11EdgeS004G013082E2LogH4 : Rat := ((41724183998690451680948 : Rat) / 375497198645389367550971)
def q11EdgeS004G013082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082E2LogP1 : Rat := ((20457342824697577561 : Rat) / 307224980709864027996249)
def q11EdgeS004G013082E2LogP2 : Rat := ((418502875447205461599900158981610708721 : Rat) / 94387188772176324111641016443099384061958070001)
def q11EdgeS004G013082E2LogP3 : Rat := ((8561456796145192655840273446627650490761007810145076609481 : Rat) / 28998102249790165744731842458949459637017382938758316328399419307426249)
def q11EdgeS004G013082E2LogP4 : Rat := ((175144656757579167990513357378302083123621361528384854237999339311743905455841 : Rat) / 8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001)
def q11EdgeS004G013082E2LogP5 : Rat := ((3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801 : Rat) / 2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249)
def q11EdgeS004G013082E2LogP6 : Rat := ((73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361 : Rat) / 840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001)
theorem q11EdgeS004G013082E2LogH6_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 6 0 = q11EdgeS004G013082E2LogH6 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G013082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G013082E2LogH5_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 5 1 = q11EdgeS004G013082E2LogH5 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 307224980709864027996249 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH6)) = q11EdgeS004G013082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 5 0 q11EdgeS004G013082E2LogH6 q11EdgeS004G013082E2LogH5 q11EdgeS004G013082E2LogH6_exact hBridge32
theorem q11EdgeS004G013082E2LogH4_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 4 2 = q11EdgeS004G013082E2LogH4 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH4 = N3.frac (41724183998690451680948) (375497198645389367550971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3379474787808504307958739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (1 : Int) * (3379474787808504307958739 : Int) = (20457342824697577561 : Int) * 307224980709864027996249 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH5) = N3.frac (20457342824697577561) (3379474787808504307958739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3379474787808504307958739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (375497198645389367550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3379474787808504307958739 + (20457342824697577561 : Int) * 9) * (375497198645389367550971 : Int) = (41724183998690451680948 : Int) * 9 * 3379474787808504307958739 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH5)) = N3.frac (41724183998690451680948) (375497198645389367550971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (375497198645389367550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (375497198645389367550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41724183998690451680948 : Int) * 375497198645389367550971 = (41724183998690451680948 : Int) * 375497198645389367550971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH5)) = q11EdgeS004G013082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 4 1 q11EdgeS004G013082E2LogH5 q11EdgeS004G013082E2LogH4 q11EdgeS004G013082E2LogH5_exact hBridge32
theorem q11EdgeS004G013082E2LogH3_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 3 3 = q11EdgeS004G013082E2LogH3 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH3 = N3.frac (115368094571990723270924672115690477005896362575) (807534837273064106288484251790961396974530154453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH4 = N3.frac (41724183998690451680948) (375497198645389367550971) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (375497198645389367550971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115362119610437729469783464541565913853504307779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (41724183998690451680948 : Int) * (115362119610437729469783464541565913853504307779 : Int) = (853565936141971591601082017794736056007828 : Int) * 307224980709864027996249 * 375497198645389367550971 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH4) = N3.frac (853565936141971591601082017794736056007828) (115362119610437729469783464541565913853504307779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115362119610437729469783464541565913853504307779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (807534837273064106288484251790961396974530154453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115362119610437729469783464541565913853504307779 + (853565936141971591601082017794736056007828 : Int) * 7) * (807534837273064106288484251790961396974530154453 : Int) = (115368094571990723270924672115690477005896362575 : Int) * 7 * 115362119610437729469783464541565913853504307779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH4)) = N3.frac (115368094571990723270924672115690477005896362575) (807534837273064106288484251790961396974530154453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (807534837273064106288484251790961396974530154453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (807534837273064106288484251790961396974530154453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115368094571990723270924672115690477005896362575 : Int) * 807534837273064106288484251790961396974530154453 = (115368094571990723270924672115690477005896362575 : Int) * 807534837273064106288484251790961396974530154453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH4)) = q11EdgeS004G013082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 3 2 q11EdgeS004G013082E2LogH4 q11EdgeS004G013082E2LogH3 q11EdgeS004G013082E2LogH4_exact hBridge32
theorem q11EdgeS004G013082E2LogH2_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 2 4 = q11EdgeS004G013082E2LogH2 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH2 = N3.frac (35443810775295537665284408077246914149963558360965126996901767610792096) (177210624859828790662250148360246697781772895736856377562440895767604855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH3 = N3.frac (115368094571990723270924672115690477005896362575) (807534837273064106288484251790961396974530154453) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (807534837273064106288484251790961396974530154453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35442124971965758132450029672049339556354579147371275512488179153520971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (115368094571990723270924672115690477005896362575 : Int) * (35442124971965758132450029672049339556354579147371275512488179153520971 : Int) = (337160665955906566875681039514918721795842718770296882717691454225 : Int) * 307224980709864027996249 * 807534837273064106288484251790961396974530154453 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH3) = N3.frac (337160665955906566875681039514918721795842718770296882717691454225) (35442124971965758132450029672049339556354579147371275512488179153520971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35442124971965758132450029672049339556354579147371275512488179153520971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (177210624859828790662250148360246697781772895736856377562440895767604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 35442124971965758132450029672049339556354579147371275512488179153520971 + (337160665955906566875681039514918721795842718770296882717691454225 : Int) * 5) * (177210624859828790662250148360246697781772895736856377562440895767604855 : Int) = (35443810775295537665284408077246914149963558360965126996901767610792096 : Int) * 5 * 35442124971965758132450029672049339556354579147371275512488179153520971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH3)) = N3.frac (35443810775295537665284408077246914149963558360965126996901767610792096) (177210624859828790662250148360246697781772895736856377562440895767604855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (177210624859828790662250148360246697781772895736856377562440895767604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177210624859828790662250148360246697781772895736856377562440895767604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35443810775295537665284408077246914149963558360965126996901767610792096 : Int) * 177210624859828790662250148360246697781772895736856377562440895767604855 = (35443810775295537665284408077246914149963558360965126996901767610792096 : Int) * 177210624859828790662250148360246697781772895736856377562440895767604855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH3)) = q11EdgeS004G013082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 2 3 q11EdgeS004G013082E2LogH3 q11EdgeS004G013082E2LogH2 q11EdgeS004G013082E2LogH3_exact hBridge32
theorem q11EdgeS004G013082E2LogH1_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 1 5 = q11EdgeS004G013082E2LogH1 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH1 = N3.frac (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821) (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH2 = N3.frac (35443810775295537665284408077246914149963558360965126996901767610792096) (177210624859828790662250148360246697781772895736856377562440895767604855) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177210624859828790662250148360246697781772895736856377562440895767604855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (35443810775295537665284408077246914149963558360965126996901767610792096 : Int) * (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) = (725086188043930851009303879716887528619755662464703109764640256762107299668044251605757856 : Int) * 307224980709864027996249 * 177210624859828790662250148360246697781772895736856377562440895767604855 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH2) = N3.frac (725086188043930851009303879716887528619755662464703109764640256762107299668044251605757856) (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 + (725086188043930851009303879716887528619755662464703109764640256762107299668044251605757856 : Int) * 3) * (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) = (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821 : Int) * 3 * 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH2)) = N3.frac (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821) (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821 : Int) * 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 = (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821 : Int) * 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH2)) = q11EdgeS004G013082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 1 4 q11EdgeS004G013082E2LogH2 q11EdgeS004G013082E2LogH1 q11EdgeS004G013082E2LogH2_exact hBridge32
theorem q11EdgeS004G013082E2LogH0_exact : hsum (q11EdgeS004G013082E2LogY ^ 2) 0 6 = q11EdgeS004G013082E2LogH0 := by
  have hBridge1 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt2 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge6 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge8 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G013082E2LogH0 = N3.frac (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436) (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G013082E2LogH1 = N3.frac (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821) (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895) := rfl
  have hInt19 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20457342824697577561 : Int) * (18148568687569327591305766724212478416161765726284622451477370992069646685486774205128823820821 : Int) * (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) = (371271491419177516083219814244939213934832884043089136806074904184509172832898339709194046034204224750231014197581 : Int) * 307224980709864027996249 * 54443530804143850981364272260998284585899437911866473245102819055438653734561318482631654188895 := rfl
  have hBridge23 : ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH1) = N3.frac (371271491419177516083219814244939213934832884043089136806074904184509172832898339709194046034204224750231014197581) (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 + (371271491419177516083219814244939213934832884043089136806074904184509172832898339709194046034204224750231014197581 : Int) * 1) * (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) = (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436 : Int) * 1 * 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH1)) = N3.frac (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436) (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436 : Int) * 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 = (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436 : Int) * 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G013082E2LogY ^ 2) * q11EdgeS004G013082E2LogH1)) = q11EdgeS004G013082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 0 5 q11EdgeS004G013082E2LogH1 q11EdgeS004G013082E2LogH0 q11EdgeS004G013082E2LogH1_exact hBridge32
theorem q11EdgeS004G013082E2LogP0_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G013082E2LogP0 := by
  have hBridge1 : q11EdgeS004G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G013082E2LogP1_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G013082E2LogP1 := by
  have hBridge1 : q11EdgeS004G013082E2LogP1 = N3.frac (20457342824697577561) (307224980709864027996249) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20457342824697577561 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 1 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP0 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20457342824697577561 : Int) * 307224980709864027996249 = (20457342824697577561 : Int) * 307224980709864027996249 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP0 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 0 q11EdgeS004G013082E2LogP0 q11EdgeS004G013082E2LogP1 q11EdgeS004G013082E2LogP0_exact hBridge19
theorem q11EdgeS004G013082E2LogP2_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G013082E2LogP2 := by
  have hBridge1 : q11EdgeS004G013082E2LogP2 = N3.frac (418502875447205461599900158981610708721) (94387188772176324111641016443099384061958070001) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP1 = N3.frac (20457342824697577561) (307224980709864027996249) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94387188772176324111641016443099384061958070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20457342824697577561 : Int) * (20457342824697577561 : Int) * (94387188772176324111641016443099384061958070001 : Int) = (418502875447205461599900158981610708721 : Int) * 307224980709864027996249 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP1 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (418502875447205461599900158981610708721) (94387188772176324111641016443099384061958070001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94387188772176324111641016443099384061958070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94387188772176324111641016443099384061958070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418502875447205461599900158981610708721 : Int) * 94387188772176324111641016443099384061958070001 = (418502875447205461599900158981610708721 : Int) * 94387188772176324111641016443099384061958070001 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP1 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 1 q11EdgeS004G013082E2LogP1 q11EdgeS004G013082E2LogP2 q11EdgeS004G013082E2LogP1_exact hBridge19
theorem q11EdgeS004G013082E2LogP3_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G013082E2LogP3 := by
  have hBridge1 : q11EdgeS004G013082E2LogP3 = N3.frac (8561456796145192655840273446627650490761007810145076609481) (28998102249790165744731842458949459637017382938758316328399419307426249) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP2 = N3.frac (418502875447205461599900158981610708721) (94387188772176324111641016443099384061958070001) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (94387188772176324111641016443099384061958070001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28998102249790165744731842458949459637017382938758316328399419307426249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418502875447205461599900158981610708721 : Int) * (20457342824697577561 : Int) * (28998102249790165744731842458949459637017382938758316328399419307426249 : Int) = (8561456796145192655840273446627650490761007810145076609481 : Int) * 94387188772176324111641016443099384061958070001 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP2 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (8561456796145192655840273446627650490761007810145076609481) (28998102249790165744731842458949459637017382938758316328399419307426249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28998102249790165744731842458949459637017382938758316328399419307426249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28998102249790165744731842458949459637017382938758316328399419307426249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8561456796145192655840273446627650490761007810145076609481 : Int) * 28998102249790165744731842458949459637017382938758316328399419307426249 = (8561456796145192655840273446627650490761007810145076609481 : Int) * 28998102249790165744731842458949459637017382938758316328399419307426249 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP2 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 2 q11EdgeS004G013082E2LogP2 q11EdgeS004G013082E2LogP3 q11EdgeS004G013082E2LogP2_exact hBridge19
theorem q11EdgeS004G013082E2LogP4_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G013082E2LogP4 := by
  have hBridge1 : q11EdgeS004G013082E2LogP4 = N3.frac (175144656757579167990513357378302083123621361528384854237999339311743905455841) (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP3 = N3.frac (8561456796145192655840273446627650490761007810145076609481) (28998102249790165744731842458949459637017382938758316328399419307426249) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (28998102249790165744731842458949459637017382938758316328399419307426249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8561456796145192655840273446627650490761007810145076609481 : Int) * (20457342824697577561 : Int) * (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 : Int) = (175144656757579167990513357378302083123621361528384854237999339311743905455841 : Int) * 28998102249790165744731842458949459637017382938758316328399419307426249 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP3 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (175144656757579167990513357378302083123621361528384854237999339311743905455841) (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175144656757579167990513357378302083123621361528384854237999339311743905455841 : Int) * 8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 = (175144656757579167990513357378302083123621361528384854237999339311743905455841 : Int) * 8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP3 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 3 q11EdgeS004G013082E2LogP3 q11EdgeS004G013082E2LogP4 q11EdgeS004G013082E2LogP3_exact hBridge19
theorem q11EdgeS004G013082E2LogP5_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G013082E2LogP5 := by
  have hBridge1 : q11EdgeS004G013082E2LogP5 = N3.frac (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801) (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP4 = N3.frac (175144656757579167990513357378302083123621361528384854237999339311743905455841) (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175144656757579167990513357378302083123621361528384854237999339311743905455841 : Int) * (20457342824697577561 : Int) * (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 : Int) = (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801 : Int) * 8908941404314448342405062733617901114056271658305422894653188572708143338382761206248816140001 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP4 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801) (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801 : Int) * 2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 = (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801 : Int) * 2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP4 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 4 q11EdgeS004G013082E2LogP4 q11EdgeS004G013082E2LogP5 q11EdgeS004G013082E2LogP4_exact hBridge19
theorem q11EdgeS004G013082E2LogP6_exact : (q11EdgeS004G013082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G013082E2LogP6 := by
  have hBridge1 : q11EdgeS004G013082E2LogP6 = N3.frac (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361) (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001) := rfl
  have hBridge2 : q11EdgeS004G013082E2LogP5 = N3.frac (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801) (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249) := rfl
  have hBridge3 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hInt4 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge8 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge10 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge9.trans hBridge8
  have hInt11 : (2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3582994287203782282385753175910387152471144286622408621018491711074529375839481062459484157983801 : Int) * (20457342824697577561 : Int) * (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 : Int) = (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361 : Int) * 2737049351085815336155641989964502541354248686513322053649470041438116344960106432184094043603134083067882474686856249 * 307224980709864027996249 := rfl
  have hBridge15 : (q11EdgeS004G013082E2LogP5 * (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361) (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361 : Int) * 840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 = (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361 : Int) * 840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 := rfl
  have hBridge19 : (q11EdgeS004G013082E2LogP5 * (q11EdgeS004G013082E2LogY ^ 2)) = q11EdgeS004G013082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2LogY ^ 2) 5 q11EdgeS004G013082E2LogP5 q11EdgeS004G013082E2LogP6 q11EdgeS004G013082E2LogP5_exact hBridge19
def q11EdgeS004G013082E2LogPositive : QI := ⟨((-372089350479 : Rat) / 549755813888), ((-186044675239 : Rat) / 274877906944)⟩
theorem q11EdgeS004G013082E2LogPositive_exact : logPos q11EdgeS004G013082E2LogArgument q11EdgeS004G013082E2LogK = q11EdgeS004G013082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G013082E2LogArgument q11EdgeS004G013082E2LogK q11EdgeS004G013082E2LogDown q11EdgeS004G013082E2LogUp q11EdgeS004G013082E2LogY q11EdgeS004G013082E2LogH0 q11EdgeS004G013082E2LogP6 q11EdgeS004G013082E2LogPositive
    q11EdgeS004G013082E2LogDown_exact q11EdgeS004G013082E2LogUp_exact q11EdgeS004G013082E2LogY_exact q11EdgeS004G013082E2LogH0_exact q11EdgeS004G013082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2LogDown = N3.frac (279400886363) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G013082E2LogUp = N3.frac (1117603545453) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082E2LogY = N3.frac (4522979419) (554278793307) := rfl
  have hBridge7 : q11EdgeS004G013082E2LogH0 = N3.frac (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436) (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855) := rfl
  have hBridge8 : q11EdgeS004G013082E2LogP6 = N3.frac (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361) (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (279400886363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279400886362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G013082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (554278793307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554278793306 rfl
  have hInt15 : (0 : Int) * 554278793307 ≤ (4522979419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4522979419 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G013082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4522979419 : Int) * (16726783972571401787356117602930649358601010139354344528105789661470451061706816650575839460509631378528476465211652436 : Int) * (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) = (75654899653999510792191534341798941133257919492910022248857753693573827428746630722561036378533125976360897557578173447009214684 : Int) * 554278793307 * 16726412701079982609840034383116404419387075306470301438968983586566266552533983752236130266463597174303726234197454855 := rfl
  have hBridge21 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0) = N3.frac (75654899653999510792191534341798941133257919492910022248857753693573827428746630722561036378533125976360897557578173447009214684) (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (75654899653999510792191534341798941133257919492910022248857753693573827428746630722561036378533125976360897557578173447009214684 : Int) * (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) = (151309799307999021584383068683597882266515838985820044497715507387147654857493261445122072757066251952721795115156346894018429368 : Int) * 1 * 9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) = N3.frac (151309799307999021584383068683597882266515838985820044497715507387147654857493261445122072757066251952721795115156346894018429368) (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (466087457971011915484744851386170348975746612913795619520256424439600731764496241352035905954552281224927338433858417141498131606412272715241379091263307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4522979419 : Int) * (73298542472260706916167077287567235242266929263390086155129521710649457639717093780210381557127769315838502579089361 : Int) * (466087457971011915484744851386170348975746612913795619520256424439600731764496241352035905954552281224927338433858417141498131606412272715241379091263307 : Int) = (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 554278793307 * 840889934089285472120406763325699658573725763546688336155453642333157897975390818666213925713056472703654388801118212328132208409560574210001 := rfl
  have hBridge31 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) = N3.frac (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259) (466087457971011915484744851386170348975746612913795619520256424439600731764496241352035905954552281224927338433858417141498131606412272715241379091263307) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (554278793307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4522979419 : Int) * (4522979419 : Int) * (307224980709864027996249 : Int) = (20457342824697577561 : Int) * 554278793307 * 554278793307 := rfl
  have hBridge36 : (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) = N3.frac (20457342824697577561) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G013082E2LogY ^ 2) = (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogY) := pow_two q11EdgeS004G013082E2LogY
  have hBridge38 : (q11EdgeS004G013082E2LogY ^ 2) = N3.frac (20457342824697577561) (307224980709864027996249) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 307224980709864027996249 - (20457342824697577561 : Int) * 1) * (307224980709864027996249 : Int) = (307204523367039330418688 : Int) * 1 * 307224980709864027996249 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2)) = N3.frac (307204523367039330418688) (307224980709864027996249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (466087457971011915484744851386170348975746612913795619520256424439600731764496241352035905954552281224927338433858417141498131606412272715241379091263307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (307224980709864027996249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (466056422373281634047521499222574244296869990318160503780009347191920864920353146028926901399013968509527974414745032469642817886581613736600960745078784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (307204523367039330418688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 307224980709864027996249 * (466056422373281634047521499222574244296869990318160503780009347191920864920353146028926901399013968509527974414745032469642817886581613736600960745078784 : Int) = (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 466087457971011915484744851386170348975746612913795619520256424439600731764496241352035905954552281224927338433858417141498131606412272715241379091263307 * (307204523367039330418688 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))) = N3.frac (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259) (466056422373281634047521499222574244296869990318160503780009347191920864920353146028926901399013968509527974414745032469642817886581613736600960745078784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (466056422373281634047521499222574244296869990318160503780009347191920864920353146028926901399013968509527974414745032469642817886581613736600960745078784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * (233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 : Int) = (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 1 * 466056422373281634047521499222574244296869990318160503780009347191920864920353146028926901399013968509527974414745032469642817886581613736600960745078784 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2)))) = N3.frac (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259) (233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-1 : Rat) = N3.frac (-1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-1 : Int)
  have hBridge60 : (q11EdgeS004G013082E2LogK : Rat) = (-1 : Rat) := by simp only [q11EdgeS004G013082E2LogK, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  have hBridge61 : (q11EdgeS004G013082E2LogK : Rat) = N3.frac (-1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-1 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hBridge65 : (q11EdgeS004G013082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1117603545453 : Int) * 274877906944 - (279400886363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1117603545452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (279400886363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1117603545452 : Int) = (1 : Int) * 1099511627776 * (279400886363 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) / q11EdgeS004G013082E2LogDown) = N3.frac (1) (1117603545452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((151309799307999021584383068683597882266515838985820044497715507387147654857493261445122072757066251952721795115156346894018429368 : Int) * 233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 - (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485) * (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) = (209173746497292976203410051645412691133860310521156618841883509810188715626388447885952260607391488114052002282922814403268035002788243983628266111162083 : Int) * 9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 * 233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) = N3.frac (209173746497292976203410051645412691133860310521156618841883509810188715626388447885952260607391488114052002282922814403268035002788243983628266111162083) (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G013082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((209173746497292976203410051645412691133860310521156618841883509810188715626388447885952260607391488114052002282922814403268035002788243983628266111162083 : Int) * 500000000000000000000 + (-346573590279972654709 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) * (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Int) = (-827272688877565809563486273639938000834377993814938650756954939924092068853049494236482940737133787141650174641451713974511821370915653636346371510805232562473212910733 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogK : Rat) * L2.hi)) = N3.frac (-827272688877565809563486273639938000834377993814938650756954939924092068853049494236482940737133787141650174641451713974511821370915653636346371510805232562473212910733) (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((151309799307999021584383068683597882266515838985820044497715507387147654857493261445122072757066251952721795115156346894018429368 : Int) * 233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 + (331527799044732555784214648937048949579504799962642189848287667976581170027952732150384465273026073368917257892999599564861259 : Int) * 9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485) * (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) = (209173746497292976203410088113470586054441446784768001917267963555716711517029331197595738031320191188852538825213994436136105583686612213584218245900573 : Int) * 9271095848309491256674678842173150775694470057422295891024273928562239200330651437298986347022703012015604325004644554600008655485 * 233028211186640817023760749611287122148434995159080251890004673595960432460176573014463450699506984254763987207372516234821408943290806868300480372539392 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) = N3.frac (209173746497292976203410088113470586054441446784768001917267963555716711517029331197595738031320191188852538825213994436136105583686612213584218245900573) (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1117603545452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((209173746497292976203410088113470586054441446784768001917267963555716711517029331197595738031320191188852538825213994436136105583686612213584218245900573 : Int) * 1117603545452 + (1 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) * (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) = (209173746508760863601782432961609504007911253292222818725655804394713829219041565405389148040477658977963487550178776533996583365798730992132219979245853 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 * 1117603545452 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) / q11EdgeS004G013082E2LogDown)) = N3.frac (209173746508760863601782432961609504007911253292222818725655804394713829219041565405389148040477658977963487550178776533996583365798730992132219979245853) (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G013082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((209173746508760863601782432961609504007911253292222818725655804394713829219041565405389148040477658977963487550178776533996583365798730992132219979245853 : Int) * 1000000000000000000000 + (-693147180559945309417 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560) * (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Int) = (-827272688876472146594737329077840255147812805979275142188960229066865265316958321582596650070706567523834491748105991178573275413406042945140475957219725705768832263027 : Int) * 12816551615265244936306841228620791718163924733749413853950257047777823785309711515795489788472884134012019296405488392915177491880994377756526420489666560 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) / q11EdgeS004G013082E2LogDown)) + ((q11EdgeS004G013082E2LogK : Rat) * L2.lo)) = N3.frac (-827272688876472146594737329077840255147812805979275142188960229066865265316958321582596650070706567523834491748105991178573275413406042945140475957219725705768832263027) (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-744178700958 : Int) * 1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 ≤ (-827272688877565809563486273639938000834377993814938650756954939924092068853049494236482940737133787141650174641451713974511821370915653636346371510805232562473212910733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47190987586433122092578426973548849680855719262705823570646665072651426334334580776458514392185642169273525435966513457338022292585118465474387584838060123340188680192 rfl
  have hInt114 : (-827272688877565809563486273639938000834377993814938650756954939924092068853049494236482940737133787141650174641451713974511821370915653636346371510805232562473212910733 : Int) * 1099511627776 < ((-744178700958 : Int)+1) * 1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1175090622450917049598061186046469891751708513921099055994616801550447308074016508300107207927692376592553876336102310635067057728414253802871103871161939876659811319807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogK : Rat) * L2.hi))) = N3.frac (-744178700958) 1099511627776 := root129_rdn_cert (-744178700958 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-744178700956 : Int)-1) * 1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 < (-827272688876472146594737329077840255147812805979275142188960229066865265316958321582596650070706567523834491748105991178573275413406042945140475957219725705768832263027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27404528556567604156014687008902479773870176678088254793286287634510700945156794753960868290669731011039193753558236768909524523432454687770173345880804912477448962047 rfl
  have hInt118 : (-827272688876472146594737329077840255147812805979275142188960229066865265316958321582596650070706567523834491748105991178573275413406042945140475957219725705768832263027 : Int) * 1099511627776 ≤ (-744178700956 : Int) * 1222281610037350171690639613020018741432564233183804879565263466623098734408351089076565722319878018761827401772068824092405080020999372268345491456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1194877081480782567534624926011116261658694056505716624771977178988588033463194294322604854029208287750788208018510587323495555497566917580575318110119195087522551037952 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) / q11EdgeS004G013082E2LogDown)) + ((q11EdgeS004G013082E2LogK : Rat) * L2.lo))) = N3.frac (-744178700956) 1099511627776 := root129_rup_cert (-744178700956 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G013082E2LogPositive.lo = N3.frac (-372089350479) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G013082E2LogPositive.hi = N3.frac (-186044675239) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-744178700958 : Int) * 549755813888 = (-372089350479 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) - ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogK : Rat) * L2.hi))) = q11EdgeS004G013082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-744178700956 : Int) * 274877906944 = (-186044675239 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogH0)) + ((2 : Rat) * ((q11EdgeS004G013082E2LogY * q11EdgeS004G013082E2LogP6) / ((1 : Rat) - (q11EdgeS004G013082E2LogY ^ 2))))) + ((q11EdgeS004G013082E2LogUp - q11EdgeS004G013082E2LogDown) / q11EdgeS004G013082E2LogDown)) + ((q11EdgeS004G013082E2LogK : Rat) * L2.lo))) = q11EdgeS004G013082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G013082E2LogValue : QI := ⟨((-372089350479 : Rat) / 549755813888), ((-186044675239 : Rat) / 274877906944)⟩
theorem q11EdgeS004G013082E2LogValue_exact : logI q11EdgeS004G013082E2LogArgument = q11EdgeS004G013082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G013082E2LogArgument q11EdgeS004G013082E2LogK q11EdgeS004G013082E2LogPositive q11EdgeS004G013082E2LogValue q11EdgeS004G013082E2LogK_exact q11EdgeS004G013082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2LogArgument = N3.frac (15824510368121002447561157770865722886688401) (31136682098785094467084575955037610025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31136682098785094467084575955037610025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31136682098785094467084575955037610024999999 rfl
  have hInt7 : (0 : Int) * 31136682098785094467084575955037610025000000 < (15824510368121002447561157770865722886688401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15824510368121002447561157770865722886688400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G013082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082E2LogPositive.lo = N3.frac (-372089350479) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G013082E2LogPositive.hi = N3.frac (-186044675239) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G013082E2LogValue.lo = N3.frac (-372089350479) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G013082E2LogValue.hi = N3.frac (-186044675239) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-372089350479 : Int) * 549755813888 = (-372089350479 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G013082E2LogPositive.lo = q11EdgeS004G013082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-186044675239 : Int) * 274877906944 = (-186044675239 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G013082E2LogPositive.hi = q11EdgeS004G013082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G013082E2AtanMagnitude : Rat := ((784829648079406507049 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082E2AtanReduced : Rat := ((784829648079406507049 : Rat) / 3899814456050000000000)
def q11EdgeS004G013082E2AtanRatio : Rat := ((-760495863732373971804 : Rat) / 16384087472279406507049)
def q11EdgeS004G013082E2AtanDown : Rat := ((-25517870509 : Rat) / 549755813888)
def q11EdgeS004G013082E2AtanUp : Rat := ((-51035741017 : Rat) / 1099511627776)
def q11EdgeS004G013082E2AtanIndex : Nat := 1
theorem q11EdgeS004G013082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G013082E2AtanArgument = q11EdgeS004G013082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G013082E2AtanArgument = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt5 : (0 : Int) * 3899814456050000000000 ≤ (784829648079406507049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784829648079406507049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G013082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082E2AtanMagnitude = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784829648079406507049 : Int) * 3899814456050000000000 = (784829648079406507049 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082E2AtanArgument = q11EdgeS004G013082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G013082E2AtanMagnitude = q11EdgeS004G013082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G013082E2AtanMagnitude = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (784829648079406507049 : Int) * 1 ≤ (1 : Int) * 3899814456050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3114984807970593492951 rfl
  have hBridge6 : q11EdgeS004G013082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G013082E2AtanReduced = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hInt8 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (784829648079406507049 : Int) * 3899814456050000000000 = (784829648079406507049 : Int) * 3899814456050000000000 := rfl
  have hBridge11 : q11EdgeS004G013082E2AtanMagnitude = q11EdgeS004G013082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G013082E2AtanIndex_exact : atIdx q11EdgeS004G013082E2AtanReduced = q11EdgeS004G013082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G013082E2AtanReduced = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt12 : (1 : Int) * 3899814456050000000000 ≤ (784829648079406507049 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2378822728585252056392 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G013082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (784829648079406507049 : Int) * 8 < (3 : Int) * 3899814456050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5420806183514747943607 rfl
  have hBridge25 : q11EdgeS004G013082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G013082E2AtanIndex]
theorem q11EdgeS004G013082E2AtanRatio_exact : (q11EdgeS004G013082E2AtanReduced - (q11EdgeS004G013082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G013082E2AtanReduced * ((q11EdgeS004G013082E2AtanIndex : Rat) / 4)) = q11EdgeS004G013082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G013082E2AtanReduced = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G013082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G013082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G013082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((784829648079406507049 : Int) * 4 - (1 : Int) * 3899814456050000000000) * (3899814456050000000000 : Int) = (-190123965933093492951 : Int) * 3899814456050000000000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G013082E2AtanReduced - ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-190123965933093492951) (3899814456050000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15599257824200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (784829648079406507049 : Int) * (1 : Int) * (15599257824200000000000 : Int) = (784829648079406507049 : Int) * 3899814456050000000000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G013082E2AtanReduced * ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (784829648079406507049) (15599257824200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15599257824200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15599257824200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15599257824200000000000 + (784829648079406507049 : Int) * 1) * (15599257824200000000000 : Int) = (16384087472279406507049 : Int) * 1 * 15599257824200000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G013082E2AtanReduced * ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (16384087472279406507049) (15599257824200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3899814456050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15599257824200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16384087472279406507049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16384087472279406507049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-190123965933093492951 : Int) * 15599257824200000000000 * (16384087472279406507049 : Int) = (-760495863732373971804 : Int) * 3899814456050000000000 * (16384087472279406507049 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G013082E2AtanReduced - ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082E2AtanReduced * ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-760495863732373971804) (16384087472279406507049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G013082E2AtanRatio = N3.frac (-760495863732373971804) (16384087472279406507049) := rfl
  have hInt35 : (16384087472279406507049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16384087472279406507049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-760495863732373971804 : Int) * 16384087472279406507049 = (-760495863732373971804 : Int) * 16384087472279406507049 := rfl
  have hBridge38 : ((q11EdgeS004G013082E2AtanReduced - ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G013082E2AtanReduced * ((q11EdgeS004G013082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G013082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G013082E2AtanDown_exact : rdn q11EdgeS004G013082E2AtanRatio = q11EdgeS004G013082E2AtanDown := by
  have hBridge1 : q11EdgeS004G013082E2AtanRatio = N3.frac (-760495863732373971804) (16384087472279406507049) := rfl
  have hInt2 : 0 < (16384087472279406507049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-51035741018 : Int) * 16384087472279406507049 ≤ (-760495863732373971804 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212456061506388207978 rfl
  have hInt4 : (-760495863732373971804 : Int) * 1099511627776 < ((-51035741018 : Int)+1) * 16384087472279406507049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14171631410773018299070 rfl
  have hBridge5 : (rdn q11EdgeS004G013082E2AtanRatio) = N3.frac (-51035741018) 1099511627776 := root129_rdn_cert (-51035741018 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51035741018 : Int) * 549755813888 = (-25517870509 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G013082E2AtanRatio) = q11EdgeS004G013082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G013082E2AtanUp_exact : rup q11EdgeS004G013082E2AtanRatio = q11EdgeS004G013082E2AtanUp := by
  have hBridge1 : q11EdgeS004G013082E2AtanRatio = N3.frac (-760495863732373971804) (16384087472279406507049) := rfl
  have hInt2 : 0 < (16384087472279406507049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-51035741017 : Int)-1) * 16384087472279406507049 < (-760495863732373971804 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2212456061506388207977 rfl
  have hInt4 : (-760495863732373971804 : Int) * 1099511627776 ≤ (-51035741017 : Int) * 16384087472279406507049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14171631410773018299071 rfl
  have hBridge5 : (rup q11EdgeS004G013082E2AtanRatio) = N3.frac (-51035741017) 1099511627776 := root129_rup_cert (-51035741017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G013082E2AtanUp = N3.frac (-51035741017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-51035741017 : Int) * 1099511627776 = (-51035741017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G013082E2AtanRatio) = q11EdgeS004G013082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G013082E2AtanH0 : Rat := ((8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G013082E2AtanH1 : Rat := ((9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G013082E2AtanH2 : Rat := ((19102247712255494288821568526877961928078993249313664200245007150501311517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G013082E2AtanH3 : Rat := ((9027914374164505415424600137719391913854799660079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G013082E2AtanH4 : Rat := ((3318685548502403403170255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G013082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G013082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G013082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G013082E2AtanP1 : Rat := ((651161715314091919081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G013082E2AtanP2 : Rat := ((424011579490790490491504101461985451884561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G013082E2AtanP3 : Rat := ((276100107414260573208967369561702260308578271133039752565208441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G013082E2AtanP4 : Rat := ((179785819542274942903849585848636497685853865024181922870410377922304026826470162721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G013082E2AtanP5 : Rat := ((117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G013082E2AtanP6 : Rat := ((76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G013082E2AtanH6_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 6 0 = q11EdgeS004G013082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G013082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G013082E2AtanH5_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 5 1 = q11EdgeS004G013082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-651161715314091919081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH6)) = q11EdgeS004G013082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 5 0 q11EdgeS004G013082E2AtanH6 q11EdgeS004G013082E2AtanH5 q11EdgeS004G013082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17299dc5aaf5d743 : q11EdgeS004G013082E2AtanH4 = N3.frac (3318685548502403403170255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanH4_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 4 2 = q11EdgeS004G013082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH4 = N3.frac (3318685548502403403170255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17299dc5aaf5d743
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-651161715314091919081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-651161715314091919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH5) = N3.frac (-651161715314091919081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-651161715314091919081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318685548502403403170255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH5)) = N3.frac (3318685548502403403170255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318685548502403403170255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318685548502403403170255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH5)) = q11EdgeS004G013082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 4 1 q11EdgeS004G013082E2AtanH5 q11EdgeS004G013082E2AtanH4 q11EdgeS004G013082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a42fc6252a145551 : q11EdgeS004G013082E2AtanH3 = N3.frac (9027914374164505415424600137719391913854799660079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanH3_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 3 3 = q11EdgeS004G013082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH3 = N3.frac (9027914374164505415424600137719391913854799660079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a42fc6252a145551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH4 = N3.frac (3318685548502403403170255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_17299dc5aaf5d743
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-651161715314091919081 : Int) * (3318685548502403403170255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2161000974350912994385680673229895752326135655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH4) = N3.frac (-2161000974350912994385680673229895752326135655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2161000974350912994385680673229895752326135655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027914374164505415424600137719391913854799660079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH4)) = N3.frac (9027914374164505415424600137719391913854799660079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027914374164505415424600137719391913854799660079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027914374164505415424600137719391913854799660079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH4)) = q11EdgeS004G013082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 3 2 q11EdgeS004G013082E2AtanH4 q11EdgeS004G013082E2AtanH3 q11EdgeS004G013082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b96946b22218afde : q11EdgeS004G013082E2AtanH2 = N3.frac (19102247712255494288821568526877961928078993249313664200245007150501311517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanH2_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 2 4 = q11EdgeS004G013082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH2 = N3.frac (19102247712255494288821568526877961928078993249313664200245007150501311517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b96946b22218afde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH3 = N3.frac (9027914374164505415424600137719391913854799660079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a42fc6252a145551
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-651161715314091919081 : Int) * (9027914374164505415424600137719391913854799660079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-5878632209589705989514944670790525223096164308529466133101999574067399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH3) = N3.frac (-5878632209589705989514944670790525223096164308529466133101999574067399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-5878632209589705989514944670790525223096164308529466133101999574067399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19102247712255494288821568526877961928078993249313664200245007150501311517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH3)) = N3.frac (19102247712255494288821568526877961928078993249313664200245007150501311517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19102247712255494288821568526877961928078993249313664200245007150501311517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19102247712255494288821568526877961928078993249313664200245007150501311517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH3)) = q11EdgeS004G013082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 2 3 q11EdgeS004G013082E2AtanH3 q11EdgeS004G013082E2AtanH2 q11EdgeS004G013082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1931372907e13d3f : q11EdgeS004G013082E2AtanH1 = N3.frac (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanH1_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 1 5 = q11EdgeS004G013082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH1 = N3.frac (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1931372907e13d3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH2 = N3.frac (19102247712255494288821568526877961928078993249313664200245007150501311517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b96946b22218afde
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-651161715314091919081 : Int) * (19102247712255494288821568526877961928078993249313664200245007150501311517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12438652386666975821984727975114079029384273091172894043005014951078658483448495980581937355877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH2) = N3.frac (-12438652386666975821984727975114079029384273091172894043005014951078658483448495980581937355877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12438652386666975821984727975114079029384273091172894043005014951078658483448495980581937355877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH2)) = N3.frac (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH2)) = q11EdgeS004G013082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 1 4 q11EdgeS004G013082E2AtanH2 q11EdgeS004G013082E2AtanH1 q11EdgeS004G013082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d0928bb749f7eeb : q11EdgeS004G013082E2AtanH0 = N3.frac (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanH0_exact : hsum (-q11EdgeS004G013082E2AtanDown ^ 2) 0 6 = q11EdgeS004G013082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge8 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (-651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G013082E2AtanH0 = N3.frac (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d0928bb749f7eeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G013082E2AtanH1 = N3.frac (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1931372907e13d3f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-651161715314091919081 : Int) * (9624534107334626559983679610407044875525786521135131595366499114090576744940925860568329040815003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6267128138430997897716795281190930478101931822342217093714791865995341492856046474932129674424250244969193268566772243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH1) = N3.frac (-6267128138430997897716795281190930478101931822342217093714791865995341492856046474932129674424250244969193268566772243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6267128138430997897716795281190930478101931822342217093714791865995341492856046474932129674424250244969193268566772243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH1)) = N3.frac (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G013082E2AtanDown ^ 2)) * q11EdgeS004G013082E2AtanH1)) = q11EdgeS004G013082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G013082E2AtanDown ^ 2) 0 5 q11EdgeS004G013082E2AtanH1 q11EdgeS004G013082E2AtanH0 q11EdgeS004G013082E2AtanH1_exact hBridge33
theorem q11EdgeS004G013082E2AtanP0_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G013082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G013082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d131451638ac32b2 : q11EdgeS004G013082E2AtanP1 = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP1_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G013082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP1 = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d131451638ac32b2
  have hBridge2 : q11EdgeS004G013082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP0 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (651161715314091919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (651161715314091919081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP0 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 0 q11EdgeS004G013082E2AtanP0 q11EdgeS004G013082E2AtanP1 q11EdgeS004G013082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c14b6d13374e34f : q11EdgeS004G013082E2AtanP2 = N3.frac (424011579490790490491504101461985451884561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP2_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G013082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP2 = N3.frac (424011579490790490491504101461985451884561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c14b6d13374e34f
  have hBridge2 : q11EdgeS004G013082E2AtanP1 = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d131451638ac32b2
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (651161715314091919081 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (424011579490790490491504101461985451884561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP1 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (424011579490790490491504101461985451884561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424011579490790490491504101461985451884561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (424011579490790490491504101461985451884561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP1 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 1 q11EdgeS004G013082E2AtanP1 q11EdgeS004G013082E2AtanP2 q11EdgeS004G013082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18e29a9b547a8090 : q11EdgeS004G013082E2AtanP3 = N3.frac (276100107414260573208967369561702260308578271133039752565208441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP3_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G013082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP3 = N3.frac (276100107414260573208967369561702260308578271133039752565208441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18e29a9b547a8090
  have hBridge2 : q11EdgeS004G013082E2AtanP2 = N3.frac (424011579490790490491504101461985451884561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c14b6d13374e34f
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424011579490790490491504101461985451884561 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (276100107414260573208967369561702260308578271133039752565208441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP2 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (276100107414260573208967369561702260308578271133039752565208441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276100107414260573208967369561702260308578271133039752565208441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (276100107414260573208967369561702260308578271133039752565208441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP2 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 2 q11EdgeS004G013082E2AtanP2 q11EdgeS004G013082E2AtanP3 q11EdgeS004G013082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b0eddb64e92844f8 : q11EdgeS004G013082E2AtanP4 = N3.frac (179785819542274942903849585848636497685853865024181922870410377922304026826470162721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP4_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G013082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP4 = N3.frac (179785819542274942903849585848636497685853865024181922870410377922304026826470162721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b0eddb64e92844f8
  have hBridge2 : q11EdgeS004G013082E2AtanP3 = N3.frac (276100107414260573208967369561702260308578271133039752565208441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_18e29a9b547a8090
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276100107414260573208967369561702260308578271133039752565208441 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (179785819542274942903849585848636497685853865024181922870410377922304026826470162721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP3 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (179785819542274942903849585848636497685853865024181922870410377922304026826470162721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179785819542274942903849585848636497685853865024181922870410377922304026826470162721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (179785819542274942903849585848636497685853865024181922870410377922304026826470162721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP3 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 3 q11EdgeS004G013082E2AtanP3 q11EdgeS004G013082E2AtanP4 q11EdgeS004G013082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09ddc2791b3a8abb : q11EdgeS004G013082E2AtanP5 = N3.frac (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP5_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G013082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP5 = N3.frac (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09ddc2791b3a8abb
  have hBridge2 : q11EdgeS004G013082E2AtanP4 = N3.frac (179785819542274942903849585848636497685853865024181922870410377922304026826470162721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b0eddb64e92844f8
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179785819542274942903849585848636497685853865024181922870410377922304026826470162721 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP4 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP4 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 4 q11EdgeS004G013082E2AtanP4 q11EdgeS004G013082E2AtanP5 q11EdgeS004G013082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b6d346c4d37fe58 : q11EdgeS004G013082E2AtanP6 = N3.frac (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanP6_exact : (q11EdgeS004G013082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G013082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G013082E2AtanP6 = N3.frac (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8b6d346c4d37fe58
  have hBridge2 : q11EdgeS004G013082E2AtanP5 = N3.frac (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09ddc2791b3a8abb
  have hBridge3 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-25517870509 : Int) * (-25517870509 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (651161715314091919081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G013082E2AtanDown ^ 2) = (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanDown) := pow_two q11EdgeS004G013082E2AtanDown
  have hBridge10 : (q11EdgeS004G013082E2AtanDown ^ 2) = N3.frac (651161715314091919081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (117069642642297539906381266248447691526479431533853273299860589068121546531365263852795546093225234779401 : Int) * (651161715314091919081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G013082E2AtanP5 * (q11EdgeS004G013082E2AtanDown ^ 2)) = N3.frac (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G013082E2AtanP5 * (q11EdgeS004G013082E2AtanDown ^ 2)) = q11EdgeS004G013082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G013082E2AtanDown ^ 2) 5 q11EdgeS004G013082E2AtanP5 q11EdgeS004G013082E2AtanP6 q11EdgeS004G013082E2AtanP5_exact hBridge19
def q11EdgeS004G013082E2AtanSeries : QI := ⟨((-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701 : Rat) / (45045 * 2 ^ 507)), ((-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G013082E2AtanShifted : QI := ⟨((357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G013082E2AtanPositive : QI := ⟨((357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Rat) / (4295825958251953125 * 2 ^ 507)), ((357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G013082E2AtanValue : QI := ⟨((109178876367 : Rat) / 549755813888), ((6823679773 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_6f3d4d352c10d064 : q11EdgeS004G013082E2AtanSeries.lo = N3.frac (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_071bf8c30d76c911 : q11EdgeS004G013082E2AtanSeries.hi = N3.frac (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanSeries_exact : atser q11EdgeS004G013082E2AtanRatio = q11EdgeS004G013082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G013082E2AtanRatio q11EdgeS004G013082E2AtanDown q11EdgeS004G013082E2AtanUp q11EdgeS004G013082E2AtanH0 q11EdgeS004G013082E2AtanP6 q11EdgeS004G013082E2AtanSeries
    q11EdgeS004G013082E2AtanDown_exact q11EdgeS004G013082E2AtanUp_exact q11EdgeS004G013082E2AtanH0_exact q11EdgeS004G013082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2AtanDown = N3.frac (-25517870509) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G013082E2AtanUp = N3.frac (-51035741017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G013082E2AtanH0 = N3.frac (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d0928bb749f7eeb
  have hBridge7 : q11EdgeS004G013082E2AtanP6 = N3.frac (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8b6d346c4d37fe58
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-25517870509 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25517870508 rfl
  have hBridge11 : q11EdgeS004G013082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-25517870509 : Int) * (8731521765974008712217283137326656866936381048796075235990498753459535918554365378712295555008854642260308629861872743917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-222809841770639756577998477370090894364358215144259858219427163545106353340904666210653103138852239109602074687190479235510523443753 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) = N3.frac (-222809841770639756577998477370090894364358215144259858219427163545106353340904666210653103138852239109602074687190479235510523443753) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G013082E2AtanDown) = N3.frac (25517870509) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-25517870509) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (25517870509 : Int) * (76231269314166226349366270706411287896215063318605204978442852467935068057981532491616010020932566719382907957353845777650481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) = N3.frac (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat)) = N3.frac (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-222809841770639756577998477370090894364358215144259858219427163545106353340904666210653103138852239109602074687190479235510523443753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) - (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat))) = N3.frac (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-222809841770639756577998477370090894364358215144259858219427163545106353340904666210653103138852239109602074687190479235510523443753 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1945259659095599003284312290098443200631535016979403431133306845733358141323674850034433471865403616966215985643621130847241380419564829 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-875421854387523641136163397841555887731448455936026274370498180633663249743825534486758733977473880892173562009680800375329562230599695640867985919880452731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) + (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat))) = N3.frac (-875421854387523641136163397841555887731448455936026274370498180633663249743825534486758733977473880892173562009680800375329562230599695640867985919880452731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-51035741017 : Int) * 549755813888 - (-25517870509 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G013082E2AtanUp - q11EdgeS004G013082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-875421854387523641136163397841555887731448455936026274370498180633663249743825534486758733977473880892173562009680800375329562230599695640867985919880452731 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) + (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G013082E2AtanUp - q11EdgeS004G013082E2AtanDown)) = N3.frac (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G013082E2AtanSeries.lo = N3.frac (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f3d4d352c10d064
  have hBridge53 : q11EdgeS004G013082E2AtanSeries.hi = N3.frac (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_071bf8c30d76c911
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) - (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat))) = q11EdgeS004G013082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G013082E2AtanDown * q11EdgeS004G013082E2AtanH0) + (((-q11EdgeS004G013082E2AtanDown) * q11EdgeS004G013082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G013082E2AtanUp - q11EdgeS004G013082E2AtanDown)) = q11EdgeS004G013082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2ae42cdcc9a6c787 : q11EdgeS004G013082E2AtanShifted.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5cfbbf00257d69fe : q11EdgeS004G013082E2AtanShifted.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanShifted_exact : atanS q11EdgeS004G013082E2AtanReduced = q11EdgeS004G013082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G013082E2AtanReduced q11EdgeS004G013082E2AtanRatio q11EdgeS004G013082E2AtanIndex q11EdgeS004G013082E2AtanSeries q11EdgeS004G013082E2AtanShifted
    q11EdgeS004G013082E2AtanIndex_exact q11EdgeS004G013082E2AtanRatio_exact q11EdgeS004G013082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G013082E2AtanSeries.lo = N3.frac (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f3d4d352c10d064
  have hBridge9 : q11EdgeS004G013082E2AtanSeries.hi = N3.frac (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_071bf8c30d76c911
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-875421854387523654616812835374056980491732626318237654747035848300929027497641975418930653350540591630797522036927865951206342740894132412250752227464717701 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G013082E2AtanSeries.lo) = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-875421854370358215910457359015556858530272531101743363806979671662660963947155018132371973435686870587913918962696620185832032771575592361513305645024270971 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G013082E2AtanSeries.hi) = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G013082E2AtanShifted.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ae42cdcc9a6c787
  have hBridge21 : q11EdgeS004G013082E2AtanShifted.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cfbbf00257d69fe
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G013082E2AtanSeries.lo) = q11EdgeS004G013082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G013082E2AtanSeries.hi) = q11EdgeS004G013082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G013082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9791a308b4f493b1 : q11EdgeS004G013082E2AtanPositive.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08578b1b66837504 : q11EdgeS004G013082E2AtanPositive.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G013082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G013082E2AtanPositive_exact : atanP q11EdgeS004G013082E2AtanMagnitude = q11EdgeS004G013082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G013082E2AtanMagnitude q11EdgeS004G013082E2AtanReduced q11EdgeS004G013082E2AtanShifted q11EdgeS004G013082E2AtanPositive
    q11EdgeS004G013082E2AtanReduced_exact q11EdgeS004G013082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2AtanMagnitude = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (784829648079406507049 : Int) * 1 ≤ (1 : Int) * 3899814456050000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3114984807970593492951 rfl
  have hBridge8 : q11EdgeS004G013082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082E2AtanShifted.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ae42cdcc9a6c787
  have hBridge10 : q11EdgeS004G013082E2AtanShifted.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5cfbbf00257d69fe
  have hBridge11 : q11EdgeS004G013082E2AtanPositive.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9791a308b4f493b1
  have hBridge12 : q11EdgeS004G013082E2AtanPositive.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08578b1b66837504
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G013082E2AtanShifted.lo = q11EdgeS004G013082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G013082E2AtanShifted.hi = q11EdgeS004G013082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G013082E2AtanValue_exact : atanI q11EdgeS004G013082E2AtanArgument = q11EdgeS004G013082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G013082E2AtanArgument q11EdgeS004G013082E2AtanMagnitude q11EdgeS004G013082E2AtanPositive q11EdgeS004G013082E2AtanValue
    q11EdgeS004G013082E2AtanMagnitude_exact q11EdgeS004G013082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2AtanArgument = N3.frac (784829648079406507049) (3899814456050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3899814456050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3899814456049999999999 rfl
  have hInt7 : (0 : Int) * 3899814456050000000000 ≤ (784829648079406507049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784829648079406507049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G013082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G013082E2AtanPositive.lo = N3.frac (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9791a308b4f493b1
  have hBridge10 : q11EdgeS004G013082E2AtanPositive.hi = N3.frac (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08578b1b66837504
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (218357752734 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1236370411757339218171939136015743855151608022459376023416304053064013737873022666356936616958158974335574920631042320134918415224236864993061202173539093812997453326057472 rfl
  have hInt13 : (357456557943389541016643105697716075499656264174805094805261791839466615980620824800412655657067382371032550796421311552019103781193602127243917561696225545055788728689547 : Int) * 1099511627776 < ((218357752734 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 563554880389654318629136668349480800751695700245822382861465230088944597808722515829548994721776972427873452007213824867647396801024457395698362343836906187002546673942527 rfl
  have hBridge14 : (rdn q11EdgeS004G013082E2AtanPositive.lo) = N3.frac (218357752734) 1099511627776 := root129_rdn_cert (218357752734 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((218357752736 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1236371829263963254867392147261921714552529437070554092218818530189618738005696665720903480813111672662655645450689018208022815626794068720133648314689776748975408518529023 rfl
  have hInt17 : (357456557945026564822652650606360431260073686704908366968254786980024342462221521494175111474363425172509137120091627873548769040084629726653178841817500021841669674130549 : Int) * 1099511627776 ≤ (218357752736 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 563553462883030281933683657103302941350774285634644314058950752963339597676048516465582130866824274100792727187567126794542996398467253668625916202686223251024591481470976 rfl
  have hBridge18 : (rup q11EdgeS004G013082E2AtanPositive.hi) = N3.frac (218357752736) 1099511627776 := root129_rup_cert (218357752736 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G013082E2AtanValue.lo = N3.frac (109178876367) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G013082E2AtanValue.hi = N3.frac (6823679773) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (218357752734 : Int) * 549755813888 = (109178876367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G013082E2AtanPositive.lo) = q11EdgeS004G013082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (218357752736 : Int) * 34359738368 = (6823679773 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G013082E2AtanPositive.hi) = q11EdgeS004G013082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G013082E2 : EV := ⟨⟨((-1699148649 : Rat) / 34359738368), ((-54372756765 : Rat) / 1099511627776)⟩, ⟨((-372089350479 : Rat) / 1099511627776), ((-186044675239 : Rat) / 549755813888)⟩, ⟨((109178876367 : Rat) / 549755813888), ((6823679773 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS004G013082E2AtU_exact : edge q11EdgeS004G013082E2U q11EdgeS004G013082Y = q11EdgeS004G013082E2 := by
  refine q11Edge082_exact q11EdgeS004G013082E2U q11EdgeS004G013082Y q11EdgeS004G013082E2LogArgument q11EdgeS004G013082E2AtanArgument q11EdgeS004G013082E2LogValue q11EdgeS004G013082E2AtanValue q11EdgeS004G013082E2
    q11EdgeS004G013082E2LogArgument_exact q11EdgeS004G013082E2AtanArgument_exact q11EdgeS004G013082E2LogValue_exact q11EdgeS004G013082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G013082E2U = N3.frac (784829648079406507049) (5580025277611661005000) := rfl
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
  have hInt18 : (0 : Int) * 5580025277611661005000 ≤ (784829648079406507049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 784829648079406507049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G013082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1116005055522332201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116005055522332200 rfl
  have hInt22 : (0 : Int) * 1116005055522332201 ≤ (779962891210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 779962891210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G013082E2LogValue.lo = N3.frac (-372089350479) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G013082E2LogValue.hi = N3.frac (-186044675239) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-372089350479 : Int) * (1099511627776 : Int) = (-372089350479 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) = N3.frac (-372089350479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-186044675239 : Int) * (549755813888 : Int) = (-186044675239 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) = N3.frac (-186044675239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G013082E2AtanValue.lo = N3.frac (109178876367) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G013082E2AtanValue.hi = N3.frac (6823679773) (34359738368) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-372089350479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1471600978255 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1471600978255) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (784829648079406507049 : Int) * (-1471600978255 : Int) * (1227060535203604736241330814976000 : Int) = (-230991215575436399538624190643899 : Int) * 5580025277611661005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) - (1 : Rat))) = N3.frac (-230991215575436399538624190643899) (1227060535203604736241330814976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (779962891210000000 : Int) * (109178876367 : Int) * (4793205215639081000942698496 : Int) = (665277125548941101828671875 : Int) * 1116005055522332201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.lo) = N3.frac (665277125548941101828671875) (4793205215639081000942698496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4793205215639081000942698496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1227060535203604736241330814976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-230991215575436399538624190643899 : Int) * 4793205215639081000942698496 + (665277125548941101828671875 : Int) * 1227060535203604736241330814976000) * (1227060535203604736241330814976000 : Int) = (-60680271434907477470484190643899 : Int) * 1227060535203604736241330814976000 * 4793205215639081000942698496 := rfl
  have hBridge57 : ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.lo)) = N3.frac (-60680271434907477470484190643899) (1227060535203604736241330814976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-186044675239 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-735800489127 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) - (1 : Rat)) = N3.frac (-735800489127) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5580025277611661005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (784829648079406507049 : Int) * (-735800489127 : Int) * (3067651338009011840603327037440000 : Int) = (-577478038938198584022520773356223 : Int) * 5580025277611661005000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) - (1 : Rat))) = N3.frac (-577478038938198584022520773356223) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1116005055522332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (299575325977442562558918656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (779962891210000000 : Int) * (6823679773 : Int) * (299575325977442562558918656 : Int) = (41579820347189660119765625 : Int) * 1116005055522332201 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.hi) = N3.frac (41579820347189660119765625) (299575325977442562558918656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299575325977442562558918656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3067651338009011840603327037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-577478038938198584022520773356223 : Int) * 299575325977442562558918656 + (41579820347189660119765625 : Int) * 3067651338009011840603327037440000) * (3067651338009011840603327037440000 : Int) = (-151700678582976464396120773356223 : Int) * 3067651338009011840603327037440000 * 299575325977442562558918656 := rfl
  have hBridge77 : ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.hi)) = N3.frac (-151700678582976464396120773356223) (3067651338009011840603327037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1227060535203604736241330814976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-54372756768 : Int) * 1227060535203604736241330814976000 ≤ (-60680271434907477470484190643899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 952865898936555501565960704229376 rfl
  have hInt80 : (-60680271434907477470484190643899 : Int) * 1099511627776 < ((-54372756768 : Int)+1) * 1227060535203604736241330814976000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274194636267049234675370110746623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.lo))) = N3.frac (-54372756768) 1099511627776 := root129_rdn_cert (-54372756768 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3067651338009011840603327037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-54372756765 : Int)-1) * 3067651338009011840603327037440000 < (-151700678582976464396120773356223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966218073862603324287773889789951 rfl
  have hInt84 : (-151700678582976464396120773356223 : Int) * 1099511627776 ≤ (-54372756765 : Int) * 3067651338009011840603327037440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2101433264146408516315553147650048 rfl
  have hBridge85 : (rup ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.hi))) = N3.frac (-54372756765) 1099511627776 := root129_rup_cert (-54372756765 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G013082E2.g.lo = N3.frac (-1699148649) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-54372756768 : Int) * 34359738368 = (-1699148649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.lo))) = q11EdgeS004G013082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G013082E2.g.hi = N3.frac (-54372756765) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-54372756765 : Int) * 1099511627776 = (-54372756765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G013082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G013082Y * q11EdgeS004G013082E2AtanValue.hi))) = q11EdgeS004G013082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G013082E2.l.lo = N3.frac (-372089350479) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-372089350479 : Int) * 1099511627776 = (-372089350479 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.lo) = q11EdgeS004G013082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G013082E2.l.hi = N3.frac (-186044675239) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-186044675239 : Int) * 549755813888 = (-186044675239 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G013082E2LogValue.hi) = q11EdgeS004G013082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G013082E2.a.lo = N3.frac (109178876367) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (109178876367 : Int) * 549755813888 = (109178876367 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G013082E2AtanValue.lo = q11EdgeS004G013082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G013082E2.a.hi = N3.frac (6823679773) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (6823679773 : Int) * 34359738368 = (6823679773 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS004G013082E2AtanValue.hi = q11EdgeS004G013082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G013082E2_exact : edge (q11EdgeS004G013082X - 2) q11EdgeS004G013082Y = q11EdgeS004G013082E2 := by
  rw [q11EdgeS004G013082E2U_exact]
  exact q11EdgeS004G013082E2AtU_exact

end Li2Lean.P0.Q11Data
end
