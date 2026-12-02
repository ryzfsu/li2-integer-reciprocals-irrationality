/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082F01U : Rat := ((1232102031512924645509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082F01LogArgument : Rat := ((1531857825595088848301435799528533313869081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082F01AtanArgument : Rat := ((1232102031512924645509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082F01U_exact : q11EdgeS003G026082X + frequencyEdge 1 = q11EdgeS003G026082F01U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 2 + (3 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (1232102031512924645509 : Int) * 320910158181156205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G026082X + frequencyEdge 1) = N3.frac (1232102031512924645509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082F01U = N3.frac (1232102031512924645509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1232102031512924645509 : Int) * 320910158181156205000 = (1232102031512924645509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X + frequencyEdge 1) = q11EdgeS003G026082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082F01LogArgument_exact : q11EdgeS003G026082F01U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082F01LogArgument := by
  have hBridge1 : q11EdgeS003G026082F01U = N3.frac (1232102031512924645509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1232102031512924645509 : Int) * (1232102031512924645509 : Int) * (102983329623854696771278350610002025000000 : Int) = (1518075416058275956226279549528533313869081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082F01U * q11EdgeS003G026082F01U) = N3.frac (1518075416058275956226279549528533313869081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01U ^ 2) = (q11EdgeS003G026082F01U * q11EdgeS003G026082F01U) := pow_two q11EdgeS003G026082F01U
  have hBridge8 : (q11EdgeS003G026082F01U ^ 2) = N3.frac (1518075416058275956226279549528533313869081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1518075416058275956226279549528533313869081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082F01U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082F01LogArgument = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 = (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082F01U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082F01AtanArgument_exact : q11EdgeS003G026082F01U / q11EdgeS003G026082Y = q11EdgeS003G026082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G026082F01U = N3.frac (1232102031512924645509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1232102031512924645509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (1232102031512924645509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082F01U / q11EdgeS003G026082Y) = N3.frac (1232102031512924645509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082F01AtanArgument = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1232102031512924645509 : Int) * 117398507387500000000 = (1232102031512924645509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082F01U / q11EdgeS003G026082Y) = q11EdgeS003G026082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082F01LogK : Int := 4
def q11EdgeS003G026082F01LogDown : Rat := ((511094701411 : Rat) / 549755813888)
def q11EdgeS003G026082F01LogUp : Rat := ((1022189402823 : Rat) / 1099511627776)
def q11EdgeS003G026082F01LogY : Rat := ((-38661112477 : Rat) / 1060850515299)
theorem q11EdgeS003G026082F01LogK_exact : logRed q11EdgeS003G026082F01LogArgument = q11EdgeS003G026082F01LogK := by
  have hBridge1 : q11EdgeS003G026082F01LogArgument = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (22093822874586407154496224838070716025321 : Int) * 1531857825595088848301435799528533313869081 + (-328641495583449516121121482267603751232579 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082F01LogArgument.num = (1531857825595088848301435799528533313869081 : Int) ∧ q11EdgeS003G026082F01LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (22093822874586407154496224838070716025321) (-328641495583449516121121482267603751232579) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1531857825595088848301435799528533313869081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1531857825595088848301435799528533313869081 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1531857825595088848301435799528533313869081 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1647733273981675148340453609760032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1531857825595088848301435799528533313869081 : Int) * 1 * (1647733273981675148340453609760032400000000 : Int) = (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082F01LogArgument / pow2z (4 : Int)) = N3.frac (1531857825595088848301435799528533313869081) (1647733273981675148340453609760032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1647733273981675148340453609760032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647733273981675148340453609760032399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1531857825595088848301435799528533313869081 : Int) * 3 ≤ (4 : Int) * 1647733273981675148340453609760032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995359619141434048457507040454529658392757 rfl
  have hBridge42 : (q11EdgeS003G026082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1647733273981675148340453609760032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647733273981675148340453609760032399999999 rfl
  have hInt45 : (2 : Int) * 1647733273981675148340453609760032400000000 ≤ (1531857825595088848301435799528533313869081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1300106928821916248223400179065535141607243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G026082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1531857825595088848301435799528533313869081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G026082F01LogDown_exact : rdn (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK) = q11EdgeS003G026082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogArgument = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1647733273981675148340453609760032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531857825595088848301435799528533313869081 : Int) * 1 * (1647733273981675148340453609760032400000000 : Int) = (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK) = N3.frac (1531857825595088848301435799528533313869081) (1647733273981675148340453609760032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1647733273981675148340453609760032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1022189402822 : Int) * 1647733273981675148340453609760032400000000 ≤ (1531857825595088848301435799528533313869081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192625413930268952375927610665334067193856 rfl
  have hInt18 : (1531857825595088848301435799528533313869081 : Int) * 1099511627776 < ((1022189402822 : Int)+1) * 1647733273981675148340453609760032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1455107860051406195964525999094698332806143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK)) = N3.frac (1022189402822) 1099511627776 := root129_rdn_cert (1022189402822 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F01LogDown = N3.frac (511094701411) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022189402822 : Int) * 549755813888 = (511094701411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK)) = q11EdgeS003G026082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F01LogUp_exact : rup (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK) = q11EdgeS003G026082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G026082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogArgument = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1647733273981675148340453609760032400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1531857825595088848301435799528533313869081 : Int) * 1 * (1647733273981675148340453609760032400000000 : Int) = (1531857825595088848301435799528533313869081 : Int) * 102983329623854696771278350610002025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK) = N3.frac (1531857825595088848301435799528533313869081) (1647733273981675148340453609760032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1647733273981675148340453609760032400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1022189402823 : Int)-1) * 1647733273981675148340453609760032400000000 < (1531857825595088848301435799528533313869081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192625413930268952375927610665334067193855 rfl
  have hInt18 : (1531857825595088848301435799528533313869081 : Int) * 1099511627776 ≤ (1022189402823 : Int) * 1647733273981675148340453609760032400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455107860051406195964525999094698332806144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK)) = N3.frac (1022189402823) 1099511627776 := root129_rup_cert (1022189402823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F01LogUp = N3.frac (1022189402823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1022189402823 : Int) * 1099511627776 = (1022189402823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082F01LogArgument / pow2z q11EdgeS003G026082F01LogK)) = q11EdgeS003G026082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F01LogY_exact : logCoordinate q11EdgeS003G026082F01LogDown = q11EdgeS003G026082F01LogY := by
  have hBridge1 : q11EdgeS003G026082F01LogDown = N3.frac (511094701411) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((511094701411 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-38661112477 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082F01LogDown - (1 : Rat)) = N3.frac (-38661112477) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((511094701411 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1060850515299 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082F01LogDown + (1 : Rat)) = N3.frac (1060850515299) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-38661112477 : Int) * 549755813888 * (1060850515299 : Int) = (-38661112477 : Int) * 549755813888 * (1060850515299 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082F01LogDown - (1 : Rat)) / (q11EdgeS003G026082F01LogDown + (1 : Rat))) = N3.frac (-38661112477) (1060850515299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082F01LogDown = ((q11EdgeS003G026082F01LogDown - (1 : Rat)) / (q11EdgeS003G026082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082F01LogDown = N3.frac (-38661112477) (1060850515299) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt23 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-38661112477 : Int) * 1060850515299 = (-38661112477 : Int) * 1060850515299 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082F01LogDown = q11EdgeS003G026082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082F01LogH0 : Rat := ((231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724 : Rat) / 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795)
def q11EdgeS003G026082F01LogH1 : Rat := ((68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601 : Rat) / 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795)
def q11EdgeS003G026082F01LogH2 : Rat := ((36619031191487262971051616391828258870549267052457341448806802657966481184 : Rat) / 182921445575054820124887696510614381951911108140185125488623246493093135795)
def q11EdgeS003G026082F01LogH3 : Rat := ((4648759449351339420203921534471959891972458868045 : Rat) / 32507699548428069467558344679428724473237591622559)
def q11EdgeS003G026082F01LogH4 : Rat := ((458996078091604643308636 : Rat) / 4126480657970564054551137)
def q11EdgeS003G026082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F01LogP1 : Rat := ((1494681617959245075529 : Rat) / 1125403815810153833059401)
def q11EdgeS003G026082F01LogP2 : Rat := ((2234073139065266651102096815712636914629841 : Rat) / 1266533748640054654580195247250469784671594478801)
def q11EdgeS003G026082F01LogP3 : Rat := ((3339228054137362283625428729796870901971360493466752355122260889 : Rat) / 1425361913571855741232891141641151028196709933559884094716544777868258201)
def q11EdgeS003G026082F01LogP4 : Rat := ((4991082790692934265203618220868153383157807551254183397443100712205969289498047685281 : Rat) / 1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601)
def q11EdgeS003G026082F01LogP5 : Rat := ((7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649 : Rat) / 1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001)
def q11EdgeS003G026082F01LogP6 : Rat := ((11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321 : Rat) / 2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401)
theorem q11EdgeS003G026082F01LogH6_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 6 0 = q11EdgeS003G026082F01LogH6 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082F01LogH5_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 5 1 = q11EdgeS003G026082F01LogH5 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1125403815810153833059401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH6)) = q11EdgeS003G026082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 5 0 q11EdgeS003G026082F01LogH6 q11EdgeS003G026082F01LogH5 q11EdgeS003G026082F01LogH6_exact hBridge32
theorem q11EdgeS003G026082F01LogH4_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 4 2 = q11EdgeS003G026082F01LogH4 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH4 = N3.frac (458996078091604643308636) (4126480657970564054551137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12379441973911692163653411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (1 : Int) * (12379441973911692163653411 : Int) = (1494681617959245075529 : Int) * 1125403815810153833059401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH5) = N3.frac (1494681617959245075529) (12379441973911692163653411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12379441973911692163653411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4126480657970564054551137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12379441973911692163653411 + (1494681617959245075529 : Int) * 9) * (4126480657970564054551137 : Int) = (458996078091604643308636 : Int) * 9 * 12379441973911692163653411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH5)) = N3.frac (458996078091604643308636) (4126480657970564054551137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4126480657970564054551137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4126480657970564054551137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (458996078091604643308636 : Int) * 4126480657970564054551137 = (458996078091604643308636 : Int) * 4126480657970564054551137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH5)) = q11EdgeS003G026082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 4 1 q11EdgeS003G026082F01LogH5 q11EdgeS003G026082F01LogH4 q11EdgeS003G026082F01LogH5_exact hBridge32
theorem q11EdgeS003G026082F01LogH3_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 3 3 = q11EdgeS003G026082F01LogH3 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH3 = N3.frac (4648759449351339420203921534471959891972458868045) (32507699548428069467558344679428724473237591622559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH4 = N3.frac (458996078091604643308636) (4126480657970564054551137) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4126480657970564054551137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4643957078346867066794049239918389210462513088937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (458996078091604643308636 : Int) * (4643957078346867066794049239918389210462513088937 : Int) = (686053000638907629981756364795811644277968444 : Int) * 1125403815810153833059401 * 4126480657970564054551137 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH4) = N3.frac (686053000638907629981756364795811644277968444) (4643957078346867066794049239918389210462513088937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4643957078346867066794049239918389210462513088937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32507699548428069467558344679428724473237591622559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4643957078346867066794049239918389210462513088937 + (686053000638907629981756364795811644277968444 : Int) * 7) * (32507699548428069467558344679428724473237591622559 : Int) = (4648759449351339420203921534471959891972458868045 : Int) * 7 * 4643957078346867066794049239918389210462513088937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH4)) = N3.frac (4648759449351339420203921534471959891972458868045) (32507699548428069467558344679428724473237591622559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32507699548428069467558344679428724473237591622559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32507699548428069467558344679428724473237591622559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4648759449351339420203921534471959891972458868045 : Int) * 32507699548428069467558344679428724473237591622559 = (4648759449351339420203921534471959891972458868045 : Int) * 32507699548428069467558344679428724473237591622559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH4)) = q11EdgeS003G026082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 3 2 q11EdgeS003G026082F01LogH4 q11EdgeS003G026082F01LogH3 q11EdgeS003G026082F01LogH4_exact hBridge32
theorem q11EdgeS003G026082F01LogH2_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 2 4 = q11EdgeS003G026082F01LogH2 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH2 = N3.frac (36619031191487262971051616391828258870549267052457341448806802657966481184) (182921445575054820124887696510614381951911108140185125488623246493093135795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH3 = N3.frac (4648759449351339420203921534471959891972458868045) (32507699548428069467558344679428724473237591622559) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32507699548428069467558344679428724473237591622559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36584289115010964024977539302122876390382221628037025097724649298618627159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (4648759449351339420203921534471959891972458868045 : Int) * (36584289115010964024977539302122876390382221628037025097724649298618627159 : Int) = (6948415295259789214815417941076496033409084884063270216430671869570805 : Int) * 1125403815810153833059401 * 32507699548428069467558344679428724473237591622559 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH3) = N3.frac (6948415295259789214815417941076496033409084884063270216430671869570805) (36584289115010964024977539302122876390382221628037025097724649298618627159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36584289115010964024977539302122876390382221628037025097724649298618627159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182921445575054820124887696510614381951911108140185125488623246493093135795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36584289115010964024977539302122876390382221628037025097724649298618627159 + (6948415295259789214815417941076496033409084884063270216430671869570805 : Int) * 5) * (182921445575054820124887696510614381951911108140185125488623246493093135795 : Int) = (36619031191487262971051616391828258870549267052457341448806802657966481184 : Int) * 5 * 36584289115010964024977539302122876390382221628037025097724649298618627159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH3)) = N3.frac (36619031191487262971051616391828258870549267052457341448806802657966481184) (182921445575054820124887696510614381951911108140185125488623246493093135795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182921445575054820124887696510614381951911108140185125488623246493093135795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182921445575054820124887696510614381951911108140185125488623246493093135795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36619031191487262971051616391828258870549267052457341448806802657966481184 : Int) * 182921445575054820124887696510614381951911108140185125488623246493093135795 = (36619031191487262971051616391828258870549267052457341448806802657966481184 : Int) * 182921445575054820124887696510614381951911108140185125488623246493093135795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH3)) = q11EdgeS003G026082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 2 3 q11EdgeS003G026082F01LogH3 q11EdgeS003G026082F01LogH2 q11EdgeS003G026082F01LogH3_exact hBridge32
theorem q11EdgeS003G026082F01LogH1_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 1 5 = q11EdgeS003G026082F01LogH1 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH1 = N3.frac (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601) (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH2 = N3.frac (36619031191487262971051616391828258870549267052457341448806802657966481184) (182921445575054820124887696510614381951911108140185125488623246493093135795) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182921445575054820124887696510614381951911108140185125488623246493093135795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (36619031191487262971051616391828258870549267052457341448806802657966481184 : Int) * (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) = (54733792789392244193552660609509460261264004794808358847673708220520461730471249724896437346336 : Int) * 1125403815810153833059401 * 182921445575054820124887696510614381951911108140185125488623246493093135795 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH2) = N3.frac (54733792789392244193552660609509460261264004794808358847673708220520461730471249724896437346336) (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 + (54733792789392244193552660609509460261264004794808358847673708220520461730471249724896437346336 : Int) * 3) * (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) = (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601 : Int) * 3 * 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH2)) = N3.frac (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601) (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601 : Int) * 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 = (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601 : Int) * 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH2)) = q11EdgeS003G026082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 1 4 q11EdgeS003G026082F01LogH2 q11EdgeS003G026082F01LogH1 q11EdgeS003G026082F01LogH2_exact hBridge32
theorem q11EdgeS003G026082F01LogH0_exact : hsum (q11EdgeS003G026082F01LogY ^ 2) 0 6 = q11EdgeS003G026082F01LogH0 := by
  have hBridge1 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt2 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge6 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge8 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F01LogH0 = N3.frac (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724) (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F01LogH1 = N3.frac (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601) (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795) := rfl
  have hInt19 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1494681617959245075529 : Int) * (68674898074014750138888438859781093072061706813306710315022438101501068412543464376473222302132601 : Int) * (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) = (102647107766454610209399402006781344233132302727809201482487366411210249082092208154673344284557395628951011104018220929 : Int) * 1125403815810153833059401 * 205860492843676073684084658597514750835401328425535705868524293179841643852438979380244977594358795 := rfl
  have hBridge23 : ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH1) = N3.frac (102647107766454610209399402006781344233132302727809201482487366411210249082092208154673344284557395628951011104018220929) (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 + (102647107766454610209399402006781344233132302727809201482487366411210249082092208154673344284557395628951011104018220929 : Int) * 1) * (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) = (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724 : Int) * 1 * 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH1)) = N3.frac (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724) (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724 : Int) * 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 = (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724 : Int) * 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F01LogY ^ 2) * q11EdgeS003G026082F01LogH1)) = q11EdgeS003G026082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 0 5 q11EdgeS003G026082F01LogH1 q11EdgeS003G026082F01LogH0 q11EdgeS003G026082F01LogH1_exact hBridge32
theorem q11EdgeS003G026082F01LogP0_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F01LogP0 := by
  have hBridge1 : q11EdgeS003G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082F01LogP1_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F01LogP1 := by
  have hBridge1 : q11EdgeS003G026082F01LogP1 = N3.frac (1494681617959245075529) (1125403815810153833059401) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1494681617959245075529 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP0 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1494681617959245075529 : Int) * 1125403815810153833059401 = (1494681617959245075529 : Int) * 1125403815810153833059401 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP0 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 0 q11EdgeS003G026082F01LogP0 q11EdgeS003G026082F01LogP1 q11EdgeS003G026082F01LogP0_exact hBridge19
theorem q11EdgeS003G026082F01LogP2_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F01LogP2 := by
  have hBridge1 : q11EdgeS003G026082F01LogP2 = N3.frac (2234073139065266651102096815712636914629841) (1266533748640054654580195247250469784671594478801) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP1 = N3.frac (1494681617959245075529) (1125403815810153833059401) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1266533748640054654580195247250469784671594478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1494681617959245075529 : Int) * (1494681617959245075529 : Int) * (1266533748640054654580195247250469784671594478801 : Int) = (2234073139065266651102096815712636914629841 : Int) * 1125403815810153833059401 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP1 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (2234073139065266651102096815712636914629841) (1266533748640054654580195247250469784671594478801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1266533748640054654580195247250469784671594478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1266533748640054654580195247250469784671594478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2234073139065266651102096815712636914629841 : Int) * 1266533748640054654580195247250469784671594478801 = (2234073139065266651102096815712636914629841 : Int) * 1266533748640054654580195247250469784671594478801 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP1 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 1 q11EdgeS003G026082F01LogP1 q11EdgeS003G026082F01LogP2 q11EdgeS003G026082F01LogP1_exact hBridge19
theorem q11EdgeS003G026082F01LogP3_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F01LogP3 := by
  have hBridge1 : q11EdgeS003G026082F01LogP3 = N3.frac (3339228054137362283625428729796870901971360493466752355122260889) (1425361913571855741232891141641151028196709933559884094716544777868258201) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP2 = N3.frac (2234073139065266651102096815712636914629841) (1266533748640054654580195247250469784671594478801) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1266533748640054654580195247250469784671594478801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1425361913571855741232891141641151028196709933559884094716544777868258201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2234073139065266651102096815712636914629841 : Int) * (1494681617959245075529 : Int) * (1425361913571855741232891141641151028196709933559884094716544777868258201 : Int) = (3339228054137362283625428729796870901971360493466752355122260889 : Int) * 1266533748640054654580195247250469784671594478801 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP2 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (3339228054137362283625428729796870901971360493466752355122260889) (1425361913571855741232891141641151028196709933559884094716544777868258201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1425361913571855741232891141641151028196709933559884094716544777868258201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1425361913571855741232891141641151028196709933559884094716544777868258201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3339228054137362283625428729796870901971360493466752355122260889 : Int) * 1425361913571855741232891141641151028196709933559884094716544777868258201 = (3339228054137362283625428729796870901971360493466752355122260889 : Int) * 1425361913571855741232891141641151028196709933559884094716544777868258201 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP2 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 2 q11EdgeS003G026082F01LogP2 q11EdgeS003G026082F01LogP3 q11EdgeS003G026082F01LogP2_exact hBridge19
theorem q11EdgeS003G026082F01LogP4_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F01LogP4 := by
  have hBridge1 : q11EdgeS003G026082F01LogP4 = N3.frac (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281) (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP3 = N3.frac (3339228054137362283625428729796870901971360493466752355122260889) (1425361913571855741232891141641151028196709933559884094716544777868258201) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1425361913571855741232891141641151028196709933559884094716544777868258201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3339228054137362283625428729796870901971360493466752355122260889 : Int) * (1494681617959245075529 : Int) * (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 : Int) = (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281 : Int) * 1425361913571855741232891141641151028196709933559884094716544777868258201 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP3 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281) (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281 : Int) * 1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 = (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281 : Int) * 1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP3 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 3 q11EdgeS003G026082F01LogP3 q11EdgeS003G026082F01LogP4 q11EdgeS003G026082F01LogP3_exact hBridge19
theorem q11EdgeS003G026082F01LogP5_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F01LogP5 := by
  have hBridge1 : q11EdgeS003G026082F01LogP5 = N3.frac (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649) (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP4 = N3.frac (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281) (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991082790692934265203618220868153383157807551254183397443100712205969289498047685281 : Int) * (1494681617959245075529 : Int) * (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 : Int) = (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649 : Int) * 1604107736444229145590270066993621435081049312406771734040449037764999822226797241923986838397601 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP4 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649) (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649 : Int) * 1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 = (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649 : Int) * 1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP4 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 4 q11EdgeS003G026082F01LogP4 q11EdgeS003G026082F01LogP5 q11EdgeS003G026082F01LogP4_exact hBridge19
theorem q11EdgeS003G026082F01LogP6_exact : (q11EdgeS003G026082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F01LogP6 := by
  have hBridge1 : q11EdgeS003G026082F01LogP6 = N3.frac (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321) (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401) := rfl
  have hBridge2 : q11EdgeS003G026082F01LogP5 = N3.frac (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649) (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001) := rfl
  have hBridge3 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hInt4 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge8 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge10 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge9.trans hBridge8
  have hInt11 : (1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7460079700961459126518986744089751519383084752861381199533673129771394782839251735888121397742416466588649 : Int) * (1494681617959245075529 : Int) * (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 : Int) = (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321 : Int) * 1805268967564924046502011996957723141463244554817068614296896697109010886168572483806369863241088866984709770342288897001 * 1125403815810153833059401 := rfl
  have hBridge15 : (q11EdgeS003G026082F01LogP5 * (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321) (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321 : Int) * 2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 = (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321 : Int) * 2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 := rfl
  have hBridge19 : (q11EdgeS003G026082F01LogP5 * (q11EdgeS003G026082F01LogY ^ 2)) = q11EdgeS003G026082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01LogY ^ 2) 5 q11EdgeS003G026082F01LogP5 q11EdgeS003G026082F01LogP6 q11EdgeS003G026082F01LogP5_exact hBridge19
def q11EdgeS003G026082F01LogPositive : QI := ⟨((2968317914085 : Rat) / 1099511627776), ((371039739261 : Rat) / 137438953472)⟩
theorem q11EdgeS003G026082F01LogPositive_exact : logPos q11EdgeS003G026082F01LogArgument q11EdgeS003G026082F01LogK = q11EdgeS003G026082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082F01LogArgument q11EdgeS003G026082F01LogK q11EdgeS003G026082F01LogDown q11EdgeS003G026082F01LogUp q11EdgeS003G026082F01LogY q11EdgeS003G026082F01LogH0 q11EdgeS003G026082F01LogP6 q11EdgeS003G026082F01LogPositive
    q11EdgeS003G026082F01LogDown_exact q11EdgeS003G026082F01LogUp_exact q11EdgeS003G026082F01LogY_exact q11EdgeS003G026082F01LogH0_exact q11EdgeS003G026082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01LogDown = N3.frac (511094701411) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082F01LogUp = N3.frac (1022189402823) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082F01LogY = N3.frac (-38661112477) (1060850515299) := rfl
  have hBridge7 : q11EdgeS003G026082F01LogH0 = N3.frac (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724) (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795) := rfl
  have hBridge8 : q11EdgeS003G026082F01LogP6 = N3.frac (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321) (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (511094701411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511094701410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1060850515299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1060850515298 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-38661112477 : Int) * 1 < (0 : Int) * 1060850515299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38661112476 rfl
  have hBridge16 : q11EdgeS003G026082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082F01LogY) = N3.frac (38661112477) (1060850515299) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38661112477) (1060850515299))
  have hInt18 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-38661112477 : Int) * (231778831278598373911300939011581251165349516837584948036250896828734273974048894296638805793557628658666704871697760002724 : Int) * (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) = (-8960827465849497456694108024522459956927964995475477017071696195687818371655638081499836673827690723554112117899670953414264390387348 : Int) * 1060850515299 * 231676184170831919301091539609574469821116384534857138834768409462323063724966802088484132449273071263037753860593741781795 := rfl
  have hBridge22 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0) = N3.frac (-8960827465849497456694108024522459956927964995475477017071696195687818371655638081499836673827690723554112117899670953414264390387348) (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8960827465849497456694108024522459956927964995475477017071696195687818371655638081499836673827690723554112117899670953414264390387348 : Int) * (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) = (-17921654931698994913388216049044919913855929990950954034143392391375636743311276162999673347655381447108224235799341906828528780774696 : Int) * 1 * 245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) = N3.frac (-17921654931698994913388216049044919913855929990950954034143392391375636743311276162999673347655381447108224235799341906828528780774696) (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2155283934748464155593912229599385692476152576485041023449353654069975156963202137825566113139509499739181224042518336584849156075398700107103236558919678899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38661112477 : Int) * (11150443997537994898105941281593386800306639451420364269415914107170098095305896042635628806327780563839493694745234914979070321 : Int) * (2155283934748464155593912229599385692476152576485041023449353654069975156963202137825566113139509499739181224042518336584849156075398700107103236558919678899 : Int) = (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 1060850515299 * 2031656584661222355894512381121789331950069860909640162673976027084698474096397355352882402935910024289656047138659473140181275781804657603756401 := rfl
  have hBridge32 : ((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) = N3.frac (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117) (2155283934748464155593912229599385692476152576485041023449353654069975156963202137825566113139509499739181224042518336584849156075398700107103236558919678899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1060850515299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-38661112477 : Int) * (-38661112477 : Int) * (1125403815810153833059401 : Int) = (1494681617959245075529 : Int) * 1060850515299 * 1060850515299 := rfl
  have hBridge37 : (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) = N3.frac (1494681617959245075529) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082F01LogY ^ 2) = (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogY) := pow_two q11EdgeS003G026082F01LogY
  have hBridge39 : (q11EdgeS003G026082F01LogY ^ 2) = N3.frac (1494681617959245075529) (1125403815810153833059401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1125403815810153833059401 - (1494681617959245075529 : Int) * 1) * (1125403815810153833059401 : Int) = (1123909134192194587983872 : Int) * 1 * 1125403815810153833059401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2)) = N3.frac (1123909134192194587983872) (1125403815810153833059401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2155283934748464155593912229599385692476152576485041023449353654069975156963202137825566113139509499739181224042518336584849156075398700107103236558919678899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1125403815810153833059401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2152421439319272509616553203175508448754157512221378076506274162141284492373908024094340541173644999915914042094314982315351830826867209305888451834547273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1123909134192194587983872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 1125403815810153833059401 * (2152421439319272509616553203175508448754157512221378076506274162141284492373908024094340541173644999915914042094314982315351830826867209305888451834547273728 : Int) = (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 2155283934748464155593912229599385692476152576485041023449353654069975156963202137825566113139509499739181224042518336584849156075398700107103236558919678899 * (1123909134192194587983872 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))) = N3.frac (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117) (2152421439319272509616553203175508448754157512221378076506274162141284492373908024094340541173644999915914042094314982315351830826867209305888451834547273728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2152421439319272509616553203175508448754157512221378076506274162141284492373908024094340541173644999915914042094314982315351830826867209305888451834547273728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * (1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 : Int) = (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 1 * 2152421439319272509616553203175508448754157512221378076506274162141284492373908024094340541173644999915914042094314982315351830826867209305888451834547273728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2)))) = N3.frac (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117) (1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G026082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G026082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1022189402823 : Int) * 549755813888 - (511094701411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1022189402822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (511094701411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1022189402822 : Int) = (1 : Int) * 1099511627776 * (511094701411 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) / q11EdgeS003G026082F01LogDown) = N3.frac (1) (1022189402822) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17921654931698994913388216049044919913855929990950954034143392391375636743311276162999673347655381447108224235799341906828528780774696 : Int) * 1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 - (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705) * (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) = (-4316209645195091082430636523253529096402618094971281714613695598736852110935389532099524688345686228813163342339820793254594758144631297043007160752380882059 : Int) * 245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 * 1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) = N3.frac (-4316209645195091082430636523253529096402618094971281714613695598736852110935389532099524688345686228813163342339820793254594758144631297043007160752380882059) (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4316209645195091082430636523253529096402618094971281714613695598736852110935389532099524688345686228813163342339820793254594758144631297043007160752380882059 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) * (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Int) = (15239498527460818791924572287102544770269129667595826771001586983145004077646826858470442286949660472913878375059887490316559275672275440317394812328714366298936440177084261 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogK : Rat) * L2.lo)) = N3.frac (15239498527460818791924572287102544770269129667595826771001586983145004077646826858470442286949660472913878375059887490316559275672275440317394812328714366298936440177084261) (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17921654931698994913388216049044919913855929990950954034143392391375636743311276162999673347655381447108224235799341906828528780774696 : Int) * 1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 + (431088569557305931836725950149639456866022125921248280428200586391074194633744712625605232809059573708373144707277830907793369781073495117 : Int) * 245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705) * (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) = (-4316209645195091035010893871949876594362763578510941459351261747399541263833325029081363278633767839996587733343267685333548840344069897185736484834296419189 : Int) * 245773799360133068636080143727986345583846040885255030160212851595432049678243446407236541302596304627357949955102397579311772167181705 * 1076210719659636254808276601587754224377078756110689038253137081070642246186954012047170270586822499957957021047157491157675915413433604652944225917273636864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) = N3.frac (-4316209645195091035010893871949876594362763578510941459351261747399541263833325029081363278633767839996587733343267685333548840344069897185736484834296419189) (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1022189402822 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4316209645195091035010893871949876594362763578510941459351261747399541263833325029081363278633767839996587733343267685333548840344069897185736484834296419189 : Int) * 1022189402822 + (1 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) * (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) = (-4316209645137184359968218456763586077721117084839599410171764646060609633862968983749707803888419653886555036569875820906974058212815023897735654619099911029 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 * 1022189402822 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) / q11EdgeS003G026082F01LogDown)) = N3.frac (-4316209645137184359968218456763586077721117084839599410171764646060609633862968983749707803888419653886555036569875820906974058212815023897735654619099911029) (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4316209645137184359968218456763586077721117084839599410171764646060609633862968983749707803888419653886555036569875820906974058212815023897735654619099911029 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520) * (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Int) = (15239498527466341207343119385721535000327735039307651973352669620838465883513841810766256627409331155589906222855282952575696547988463386751412013516252166520727491059595419 : Int) * 59191589581279994014455213087326482340739331586087897103922539458885323540282470662594364882275237497687636157593662013672175347738848255911932425450050027520 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) / q11EdgeS003G026082F01LogDown)) + ((q11EdgeS003G026082F01LogK : Rat) * L2.hi)) = N3.frac (15239498527466341207343119385721535000327735039307651973352669620838465883513841810766256627409331155589906222855282952575696547988463386751412013516252166520727491059595419) (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2968317914085 : Int) * 5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 ≤ (15239498527460818791924572287102544770269129667595826771001586983145004077646826858470442286949660472913878375059887490316559275672275440317394812328714366298936440177084261 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5637226171773370040580682929235898823431564503745496172961696794567124972107158556469970837337230531076678847742338840112622536257772188341050276602001956668761505620033536 rfl
  have hInt115 : (15239498527460818791924572287102544770269129667595826771001586983145004077646826858470442286949660472913878375059887490316559275672275440317394812328714366298936440177084261 : Int) * 1099511627776 < ((2968317914085 : Int)+1) * 5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7723701319280755780783772970377339740139939812996211369294898823275298381816077947979304786491306700233475026221761472019430346350760869300945002350043331238494379966463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogK : Rat) * L2.lo))) = N3.frac (2968317914085) 1099511627776 := root129_rdn_cert (2968317914085 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2968317914088 : Int)-1) * 5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 < (15239498527466341207343119385721535000327735039307651973352669620838465883513841810766256627409331155589906222855282952575696547988463386751412013516252166520727491059595419 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419286391690069191345699002001262624374627441647964610529557689112441616031023037930438943114329438944091908393214250747729341866473746413714800785070138648246168682758143 rfl
  have hInt119 : (15239498527466341207343119385721535000327735039307651973352669620838465883513841810766256627409331155589906222855282952575696547988463386751412013516252166520727491059595419 : Int) * 1099511627776 ≤ (2968317914088 : Int) * 5644949873092650796361466702206276163171704443558492384330991693390400270488974634417950142123721837776912322768560601584641966604122949210351221604352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5225663481402581605015767700205013538797077001910527773801434004277958654457951596487511199009392398832820414375346350836912624737649202796636420819281861351753831317241856 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) / q11EdgeS003G026082F01LogDown)) + ((q11EdgeS003G026082F01LogK : Rat) * L2.hi))) = N3.frac (2968317914088) 1099511627776 := root129_rup_cert (2968317914088 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082F01LogPositive.lo = N3.frac (2968317914085) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G026082F01LogPositive.hi = N3.frac (371039739261) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2968317914085 : Int) * 1099511627776 = (2968317914085 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogK : Rat) * L2.lo))) = q11EdgeS003G026082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2968317914088 : Int) * 137438953472 = (371039739261 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082F01LogY * q11EdgeS003G026082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F01LogY) * q11EdgeS003G026082F01LogP6) / ((1 : Rat) - (q11EdgeS003G026082F01LogY ^ 2))))) + ((q11EdgeS003G026082F01LogUp - q11EdgeS003G026082F01LogDown) / q11EdgeS003G026082F01LogDown)) + ((q11EdgeS003G026082F01LogK : Rat) * L2.hi))) = q11EdgeS003G026082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082F01LogValue : QI := ⟨((2968317914085 : Rat) / 1099511627776), ((371039739261 : Rat) / 137438953472)⟩
theorem q11EdgeS003G026082F01LogValue_exact : logI q11EdgeS003G026082F01LogArgument = q11EdgeS003G026082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082F01LogArgument q11EdgeS003G026082F01LogK q11EdgeS003G026082F01LogPositive q11EdgeS003G026082F01LogValue q11EdgeS003G026082F01LogK_exact q11EdgeS003G026082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01LogArgument = N3.frac (1531857825595088848301435799528533313869081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (1531857825595088848301435799528533313869081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531857825595088848301435799528533313869080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F01LogPositive.lo = N3.frac (2968317914085) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082F01LogPositive.hi = N3.frac (371039739261) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G026082F01LogValue.lo = N3.frac (2968317914085) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082F01LogValue.hi = N3.frac (371039739261) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2968317914085 : Int) * 1099511627776 = (2968317914085 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082F01LogPositive.lo = q11EdgeS003G026082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (371039739261 : Int) * 137438953472 = (371039739261 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G026082F01LogPositive.hi = q11EdgeS003G026082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082F01AtanMagnitude : Rat := ((1232102031512924645509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082F01AtanReduced : Rat := ((117398507387500000000 : Rat) / 1232102031512924645509)
def q11EdgeS003G026082F01AtanRatio : Rat := ((117398507387500000000 : Rat) / 1232102031512924645509)
def q11EdgeS003G026082F01AtanDown : Rat := ((52382441005 : Rat) / 549755813888)
def q11EdgeS003G026082F01AtanUp : Rat := ((104764882011 : Rat) / 1099511627776)
def q11EdgeS003G026082F01AtanIndex : Nat := 0
theorem q11EdgeS003G026082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082F01AtanArgument = q11EdgeS003G026082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082F01AtanArgument = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (1232102031512924645509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232102031512924645509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082F01AtanMagnitude = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1232102031512924645509 : Int) * 117398507387500000000 = (1232102031512924645509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082F01AtanArgument = q11EdgeS003G026082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082F01AtanMagnitude = q11EdgeS003G026082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G026082F01AtanMagnitude = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (1232102031512924645509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114703524125424645508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (1232102031512924645509 : Int) = (117398507387500000000 : Int) * 1 * (1232102031512924645509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082F01AtanMagnitude) = N3.frac (117398507387500000000) (1232102031512924645509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082F01AtanReduced = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hInt14 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 1232102031512924645509 = (117398507387500000000 : Int) * 1232102031512924645509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082F01AtanMagnitude) = q11EdgeS003G026082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082F01AtanIndex_exact : atIdx q11EdgeS003G026082F01AtanReduced = q11EdgeS003G026082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G026082F01AtanReduced = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1232102031512924645509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232102031512924645508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (117398507387500000000 : Int) * 8 < (1 : Int) * 1232102031512924645509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292913972412924645508 rfl
  have hBridge13 : q11EdgeS003G026082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G026082F01AtanIndex]
theorem q11EdgeS003G026082F01AtanRatio_exact : (q11EdgeS003G026082F01AtanReduced - (q11EdgeS003G026082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082F01AtanReduced * ((q11EdgeS003G026082F01AtanIndex : Rat) / 4)) = q11EdgeS003G026082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G026082F01AtanReduced = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G026082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G026082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G026082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 1 - (0 : Int) * 1232102031512924645509) * (1232102031512924645509 : Int) = (117398507387500000000 : Int) * 1232102031512924645509 * 1 := rfl
  have hBridge16 : (q11EdgeS003G026082F01AtanReduced - ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (117398507387500000000) (1232102031512924645509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1232102031512924645509 * 1 := rfl
  have hBridge22 : (q11EdgeS003G026082F01AtanReduced * ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082F01AtanReduced * ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117398507387500000000 : Int) * 1 * (1232102031512924645509 : Int) = (117398507387500000000 : Int) * 1232102031512924645509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F01AtanReduced - ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F01AtanReduced * ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117398507387500000000) (1232102031512924645509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082F01AtanRatio = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hInt35 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1232102031512924645509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117398507387500000000 : Int) * 1232102031512924645509 = (117398507387500000000 : Int) * 1232102031512924645509 := rfl
  have hBridge38 : ((q11EdgeS003G026082F01AtanReduced - ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F01AtanReduced * ((q11EdgeS003G026082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082F01AtanDown_exact : rdn q11EdgeS003G026082F01AtanRatio = q11EdgeS003G026082F01AtanDown := by
  have hBridge1 : q11EdgeS003G026082F01AtanRatio = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hInt2 : 0 < (1232102031512924645509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104764882010 : Int) * 1232102031512924645509 ≤ (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 370033918428538606910 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 < ((104764882010 : Int)+1) * 1232102031512924645509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862068113084386038598 rfl
  have hBridge5 : (rdn q11EdgeS003G026082F01AtanRatio) = N3.frac (104764882010) 1099511627776 := root129_rdn_cert (104764882010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104764882010 : Int) * 549755813888 = (52382441005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082F01AtanRatio) = q11EdgeS003G026082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082F01AtanUp_exact : rup q11EdgeS003G026082F01AtanRatio = q11EdgeS003G026082F01AtanUp := by
  have hBridge1 : q11EdgeS003G026082F01AtanRatio = N3.frac (117398507387500000000) (1232102031512924645509) := rfl
  have hInt2 : 0 < (1232102031512924645509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104764882011 : Int)-1) * 1232102031512924645509 < (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370033918428538606909 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 ≤ (104764882011 : Int) * 1232102031512924645509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 862068113084386038599 rfl
  have hBridge5 : (rup q11EdgeS003G026082F01AtanRatio) = N3.frac (104764882011) 1099511627776 := root129_rup_cert (104764882011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F01AtanUp = N3.frac (104764882011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104764882011 : Int) * 1099511627776 = (104764882011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082F01AtanRatio) = q11EdgeS003G026082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082F01AtanH0 : Rat := ((1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G026082F01AtanH1 : Rat := ((1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G026082F01AtanH2 : Rat := ((19008443528533906624985039952212264232416680553890255802095239228786468637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G026082F01AtanH3 : Rat := ((8979659693315436707772505687527004447882762721839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G026082F01AtanH4 : Rat := ((3299850722809449481751759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G026082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F01AtanP1 : Rat := ((2743920125642305410025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G026082F01AtanP2 : Rat := ((7529097655904885107340504745997383370500625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G026082F01AtanP3 : Rat := ((20659242585963719488838649791471092465825304065944645430143765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G026082F01AtanP4 : Rat := ((56687311512152435705262452196697176338092147354986449959857635263682436999463125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G026082F01AtanP5 : Rat := ((155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G026082F01AtanP6 : Rat := ((426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G026082F01AtanH6_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 6 0 = q11EdgeS003G026082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082F01AtanH5_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 5 1 = q11EdgeS003G026082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2743920125642305410025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH6)) = q11EdgeS003G026082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 5 0 q11EdgeS003G026082F01AtanH6 q11EdgeS003G026082F01AtanH5 q11EdgeS003G026082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0895bb44901f056a : q11EdgeS003G026082F01AtanH4 = N3.frac (3299850722809449481751759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanH4_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 4 2 = q11EdgeS003G026082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH4 = N3.frac (3299850722809449481751759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0895bb44901f056a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2743920125642305410025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2743920125642305410025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH5) = N3.frac (-2743920125642305410025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2743920125642305410025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299850722809449481751759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH5)) = N3.frac (3299850722809449481751759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299850722809449481751759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299850722809449481751759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH5)) = q11EdgeS003G026082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 4 1 q11EdgeS003G026082F01AtanH5 q11EdgeS003G026082F01AtanH4 q11EdgeS003G026082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03feeeb5c0ced539 : q11EdgeS003G026082F01AtanH3 = N3.frac (8979659693315436707772505687527004447882762721839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanH3_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 3 3 = q11EdgeS003G026082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH3 = N3.frac (8979659693315436707772505687527004447882762721839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03feeeb5c0ced539
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH4 = N3.frac (3299850722809449481751759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0895bb44901f056a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2743920125642305410025 : Int) * (3299850722809449481751759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9054526809932156944684887843570962319759983975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH4) = N3.frac (-9054526809932156944684887843570962319759983975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9054526809932156944684887843570962319759983975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8979659693315436707772505687527004447882762721839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH4)) = N3.frac (8979659693315436707772505687527004447882762721839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8979659693315436707772505687527004447882762721839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8979659693315436707772505687527004447882762721839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH4)) = q11EdgeS003G026082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 3 2 q11EdgeS003G026082F01AtanH4 q11EdgeS003G026082F01AtanH3 q11EdgeS003G026082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_eebaf2a3fe98a29d : q11EdgeS003G026082F01AtanH2 = N3.frac (19008443528533906624985039952212264232416680553890255802095239228786468637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanH2_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 2 4 = q11EdgeS003G026082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH2 = N3.frac (19008443528533906624985039952212264232416680553890255802095239228786468637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eebaf2a3fe98a29d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH3 = N3.frac (8979659693315436707772505687527004447882762721839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03feeeb5c0ced539
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2743920125642305410025 : Int) * (8979659693315436707772505687527004447882762721839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24639468953907238756820659603930064355558703393211145763055583917035975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH3) = N3.frac (-24639468953907238756820659603930064355558703393211145763055583917035975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24639468953907238756820659603930064355558703393211145763055583917035975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19008443528533906624985039952212264232416680553890255802095239228786468637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH3)) = N3.frac (19008443528533906624985039952212264232416680553890255802095239228786468637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19008443528533906624985039952212264232416680553890255802095239228786468637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19008443528533906624985039952212264232416680553890255802095239228786468637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH3)) = q11EdgeS003G026082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 2 3 q11EdgeS003G026082F01AtanH3 q11EdgeS003G026082F01AtanH2 q11EdgeS003G026082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f3472bb38f660cd4 : q11EdgeS003G026082F01AtanH1 = N3.frac (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanH1_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 1 5 = q11EdgeS003G026082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH1 = N3.frac (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3472bb38f660cd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH2 = N3.frac (19008443528533906624985039952212264232416680553890255802095239228786468637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_eebaf2a3fe98a29d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2743920125642305410025 : Int) * (19008443528533906624985039952212264232416680553890255802095239228786468637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-10431530151015884849539861526136070019028502388230331567316613789674717701538355429212017577185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH2) = N3.frac (-10431530151015884849539861526136070019028502388230331567316613789674717701538355429212017577185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-10431530151015884849539861526136070019028502388230331567316613789674717701538355429212017577185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH2)) = N3.frac (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH2)) = q11EdgeS003G026082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 1 4 q11EdgeS003G026082F01AtanH2 q11EdgeS003G026082F01AtanH1 q11EdgeS003G026082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7aa706ea902dd02f : q11EdgeS003G026082F01AtanH0 = N3.frac (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanH0_exact : hsum (-q11EdgeS003G026082F01AtanDown ^ 2) 0 6 = q11EdgeS003G026082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge8 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (-2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F01AtanH0 = N3.frac (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7aa706ea902dd02f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F01AtanH1 = N3.frac (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f3472bb38f660cd4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2743920125642305410025 : Int) * (1916963021793242822311593006150295720892005656457030566314584212018656362983336515880570178056991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-5259993415610568288868250912144281167383245312148825020565987007055905035287316713747665801120635553991557862072734775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH1) = N3.frac (-5259993415610568288868250912144281167383245312148825020565987007055905035287316713747665801120635553991557862072734775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-5259993415610568288868250912144281167383245312148825020565987007055905035287316713747665801120635553991557862072734775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH1)) = N3.frac (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F01AtanDown ^ 2)) * q11EdgeS003G026082F01AtanH1)) = q11EdgeS003G026082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F01AtanDown ^ 2) 0 5 q11EdgeS003G026082F01AtanH1 q11EdgeS003G026082F01AtanH0 q11EdgeS003G026082F01AtanH1_exact hBridge33
theorem q11EdgeS003G026082F01AtanP0_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_125c20526400ddca : q11EdgeS003G026082F01AtanP1 = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP1_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP1 = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_125c20526400ddca
  have hBridge2 : q11EdgeS003G026082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP0 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2743920125642305410025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2743920125642305410025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP0 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 0 q11EdgeS003G026082F01AtanP0 q11EdgeS003G026082F01AtanP1 q11EdgeS003G026082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7fc5172c1af2856c : q11EdgeS003G026082F01AtanP2 = N3.frac (7529097655904885107340504745997383370500625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP2_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP2 = N3.frac (7529097655904885107340504745997383370500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc5172c1af2856c
  have hBridge2 : q11EdgeS003G026082F01AtanP1 = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_125c20526400ddca
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2743920125642305410025 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7529097655904885107340504745997383370500625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP1 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (7529097655904885107340504745997383370500625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7529097655904885107340504745997383370500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7529097655904885107340504745997383370500625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP1 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 1 q11EdgeS003G026082F01AtanP1 q11EdgeS003G026082F01AtanP2 q11EdgeS003G026082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c751d4dd16b6708e : q11EdgeS003G026082F01AtanP3 = N3.frac (20659242585963719488838649791471092465825304065944645430143765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP3_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP3 = N3.frac (20659242585963719488838649791471092465825304065944645430143765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c751d4dd16b6708e
  have hBridge2 : q11EdgeS003G026082F01AtanP2 = N3.frac (7529097655904885107340504745997383370500625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7fc5172c1af2856c
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7529097655904885107340504745997383370500625 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (20659242585963719488838649791471092465825304065944645430143765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP2 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (20659242585963719488838649791471092465825304065944645430143765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20659242585963719488838649791471092465825304065944645430143765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (20659242585963719488838649791471092465825304065944645430143765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP2 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 2 q11EdgeS003G026082F01AtanP2 q11EdgeS003G026082F01AtanP3 q11EdgeS003G026082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce9a75d7ae6d0b6f : q11EdgeS003G026082F01AtanP4 = N3.frac (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP4_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP4 = N3.frac (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce9a75d7ae6d0b6f
  have hBridge2 : q11EdgeS003G026082F01AtanP3 = N3.frac (20659242585963719488838649791471092465825304065944645430143765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c751d4dd16b6708e
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20659242585963719488838649791471092465825304065944645430143765625 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP3 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP3 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 3 q11EdgeS003G026082F01AtanP3 q11EdgeS003G026082F01AtanP4 q11EdgeS003G026082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_935231875e2650e6 : q11EdgeS003G026082F01AtanP5 = N3.frac (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP5_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP5 = N3.frac (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_935231875e2650e6
  have hBridge2 : q11EdgeS003G026082F01AtanP4 = N3.frac (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ce9a75d7ae6d0b6f
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56687311512152435705262452196697176338092147354986449959857635263682436999463125390625 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP4 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP4 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 4 q11EdgeS003G026082F01AtanP4 q11EdgeS003G026082F01AtanP5 q11EdgeS003G026082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a9cf0006d6f89b3 : q11EdgeS003G026082F01AtanP6 = N3.frac (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanP6_exact : (q11EdgeS003G026082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G026082F01AtanP6 = N3.frac (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a9cf0006d6f89b3
  have hBridge2 : q11EdgeS003G026082F01AtanP5 = N3.frac (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_935231875e2650e6
  have hBridge3 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52382441005 : Int) * (52382441005 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2743920125642305410025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F01AtanDown ^ 2) = (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanDown) := pow_two q11EdgeS003G026082F01AtanDown
  have hBridge10 : (q11EdgeS003G026082F01AtanDown ^ 2) = N3.frac (2743920125642305410025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155545454926749817263466183975338890093201389030410843880236098504713423700537930643065817287018378916015625 : Int) * (2743920125642305410025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F01AtanP5 * (q11EdgeS003G026082F01AtanDown ^ 2)) = N3.frac (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F01AtanP5 * (q11EdgeS003G026082F01AtanDown ^ 2)) = q11EdgeS003G026082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F01AtanDown ^ 2) 5 q11EdgeS003G026082F01AtanP5 q11EdgeS003G026082F01AtanP6 q11EdgeS003G026082F01AtanP5_exact hBridge19
def q11EdgeS003G026082F01AtanSeries : QI := ⟨((358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Rat) / (9009 * 2 ^ 507)), ((358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G026082F01AtanShifted : QI := ⟨((358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Rat) / (9009 * 2 ^ 507)), ((358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G026082F01AtanPositive : QI := ⟨((531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G026082F01AtanValue : QI := ⟨((405664819285 : Rat) / 274877906944), ((811329638571 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2a0084e08d67f393 : q11EdgeS003G026082F01AtanSeries.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85fef75a56cbc84d : q11EdgeS003G026082F01AtanSeries.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanSeries_exact : atser q11EdgeS003G026082F01AtanRatio = q11EdgeS003G026082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082F01AtanRatio q11EdgeS003G026082F01AtanDown q11EdgeS003G026082F01AtanUp q11EdgeS003G026082F01AtanH0 q11EdgeS003G026082F01AtanP6 q11EdgeS003G026082F01AtanSeries
    q11EdgeS003G026082F01AtanDown_exact q11EdgeS003G026082F01AtanUp_exact q11EdgeS003G026082F01AtanH0_exact q11EdgeS003G026082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01AtanDown = N3.frac (52382441005) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G026082F01AtanUp = N3.frac (104764882011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082F01AtanH0 = N3.frac (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7aa706ea902dd02f
  have hBridge7 : q11EdgeS003G026082F01AtanP6 = N3.frac (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9a9cf0006d6f89b3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52382441005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52382441005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (52382441005 : Int) * (1742297785406877373734131735609425278315513350811534665596276722058050346974156968323697871135535142947064006764015168457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (91265810957217903950897492195458977363318083875175083494109368540860604485693557652825757478201261984528822172274945518623939379285 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) = N3.frac (91265810957217903950897492195458977363318083875175083494109368540860604485693557652825757478201261984528822172274945518623939379285) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52382441005 : Int) * (426804304225696911633548487184889354972900547328140680187290494711266879893434246222458056108182032848131031231315356054931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) = N3.frac (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat)) = N3.frac (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((91265810957217903950897492195458977363318083875175083494109368540860604485693557652825757478201261984528822172274945518623939379285 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) - ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat))) = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((91265810957217903950897492195458977363318083875175083494109368540860604485693557652825757478201261984528822172274945518623939379285 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22357051286782640678655051808769465164320466294148539556251316690010201844828240089594553230173825233468195867984189147098026204346923828125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (358584184771322983765728845242770964256306748417900076140483181148122514345015667541796518941521179247526145410249164859561494683021079837854684064224774145 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) + ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat))) = N3.frac (358584184771322983765728845242770964256306748417900076140483181148122514345015667541796518941521179247526145410249164859561494683021079837854684064224774145) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104764882011 : Int) * 549755813888 - (52382441005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G026082F01AtanUp - q11EdgeS003G026082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((358584184771322983765728845242770964256306748417900076140483181148122514345015667541796518941521179247526145410249164859561494683021079837854684064224774145 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) + ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F01AtanUp - q11EdgeS003G026082F01AtanDown)) = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082F01AtanSeries.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a0084e08d67f393
  have hBridge52 : q11EdgeS003G026082F01AtanSeries.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85fef75a56cbc84d
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) - ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat))) = q11EdgeS003G026082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanH0) + ((q11EdgeS003G026082F01AtanDown * q11EdgeS003G026082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F01AtanUp - q11EdgeS003G026082F01AtanDown)) = q11EdgeS003G026082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_44ee7ecea830f1cf : q11EdgeS003G026082F01AtanShifted.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bd431c8450c426d : q11EdgeS003G026082F01AtanShifted.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanShifted_exact : atanS q11EdgeS003G026082F01AtanReduced = q11EdgeS003G026082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082F01AtanReduced q11EdgeS003G026082F01AtanRatio q11EdgeS003G026082F01AtanIndex q11EdgeS003G026082F01AtanSeries q11EdgeS003G026082F01AtanShifted
    q11EdgeS003G026082F01AtanIndex_exact q11EdgeS003G026082F01AtanRatio_exact q11EdgeS003G026082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01AtanSeries.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2a0084e08d67f393
  have hBridge5 : q11EdgeS003G026082F01AtanSeries.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85fef75a56cbc84d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G026082F01AtanSeries.lo) = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G026082F01AtanSeries.hi) = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G026082F01AtanShifted.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44ee7ecea830f1cf
  have hBridge17 : q11EdgeS003G026082F01AtanShifted.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bd431c8450c426d
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G026082F01AtanSeries.lo) = q11EdgeS003G026082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G026082F01AtanSeries.hi) = q11EdgeS003G026082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G026082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_87697fc1e05ab560 : q11EdgeS003G026082F01AtanPositive.lo = N3.frac (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a89ca71fe6ce51fc : q11EdgeS003G026082F01AtanPositive.hi = N3.frac (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G026082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F01AtanPositive_exact : atanP q11EdgeS003G026082F01AtanMagnitude = q11EdgeS003G026082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082F01AtanMagnitude q11EdgeS003G026082F01AtanReduced q11EdgeS003G026082F01AtanShifted q11EdgeS003G026082F01AtanPositive
    q11EdgeS003G026082F01AtanReduced_exact q11EdgeS003G026082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01AtanMagnitude = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (1232102031512924645509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114703524125424645508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082F01AtanShifted.lo = N3.frac (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44ee7ecea830f1cf
  have hBridge24 : q11EdgeS003G026082F01AtanShifted.hi = N3.frac (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bd431c8450c426d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (358584184774756068810870053007970770096541933384756658253186882942322971504349770812673871049878581308378074019646000897461000574825900493725620119196010497 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F01AtanShifted.hi) = N3.frac (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (358584184771291996892645364502790348354499793939182327974199491272297550020083313402039587000757001196749124488475577940088468596863201973535459227798992895 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F01AtanShifted.lo) = N3.frac (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082F01AtanPositive.lo = N3.frac (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87697fc1e05ab560
  have hBridge46 : q11EdgeS003G026082F01AtanPositive.hi = N3.frac (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a89ca71fe6ce51fc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F01AtanShifted.hi) = q11EdgeS003G026082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F01AtanShifted.lo) = q11EdgeS003G026082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082F01AtanValue_exact : atanI q11EdgeS003G026082F01AtanArgument = q11EdgeS003G026082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082F01AtanArgument q11EdgeS003G026082F01AtanMagnitude q11EdgeS003G026082F01AtanPositive q11EdgeS003G026082F01AtanValue
    q11EdgeS003G026082F01AtanMagnitude_exact q11EdgeS003G026082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01AtanArgument = N3.frac (1232102031512924645509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (1232102031512924645509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232102031512924645509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F01AtanPositive.lo = N3.frac (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_87697fc1e05ab560
  have hBridge10 : q11EdgeS003G026082F01AtanPositive.hi = N3.frac (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a89ca71fe6ce51fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622659277140 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225934967469571922061758977927699804294875833869327061562499026909141822147371543398272023758720653033788346191193640533147761844238478624038261749935185742201263275114496 rfl
  have hInt13 : (531265954753029932523938170979077456939448630045110372597321070927225782391255746102822232395295389239522094100552024008899467333113242714928907919629041214345182366507471 : Int) * 1099511627776 < ((1622659277140 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134050090959826785298456182945345126885784910671712619693054829721449844988977493039025098577266536318901328336457588467365400560813785853713651153540014257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G026082F01AtanPositive.lo) = N3.frac (1622659277140) 1099511627776 := root129_rdn_cert (1622659277140 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622659277142 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 229184178591649099946083621425714931808046671810406664893516035970679721314029883325489368090185675727763824703823219683483289391683852508500573561374527210190240871350271 rfl
  have hInt17 : (531265954753360292167597597967351428562916017060639531033797970809868402737790249987056493759953725542583838113260633409697008797521928330011864746840327927549676794306097 : Int) * 1099511627776 ≤ (1622659277142 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130800879837749607414131539447329999372614072730633016362037820659911945822319153111807754245801513624925849823828009317029873013368411969251339342100672789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G026082F01AtanPositive.hi) = N3.frac (1622659277142) 1099511627776 := root129_rup_cert (1622659277142 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082F01AtanValue.lo = N3.frac (405664819285) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G026082F01AtanValue.hi = N3.frac (811329638571) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622659277140 : Int) * 274877906944 = (405664819285 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082F01AtanPositive.lo) = q11EdgeS003G026082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622659277142 : Int) * 549755813888 = (811329638571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082F01AtanPositive.hi) = q11EdgeS003G026082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082F01 : EV := ⟨⟨((2070431602121 : Rat) / 1099511627776), ((129401975133 : Rat) / 68719476736)⟩, ⟨((2968317914085 : Rat) / 2199023255552), ((371039739261 : Rat) / 274877906944)⟩, ⟨((405664819285 : Rat) / 274877906944), ((811329638571 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G026082F01AtU_exact : edge q11EdgeS003G026082F01U q11EdgeS003G026082Y = q11EdgeS003G026082F01 := by
  refine q11Edge082_exact q11EdgeS003G026082F01U q11EdgeS003G026082Y q11EdgeS003G026082F01LogArgument q11EdgeS003G026082F01AtanArgument q11EdgeS003G026082F01LogValue q11EdgeS003G026082F01AtanValue q11EdgeS003G026082F01
    q11EdgeS003G026082F01LogArgument_exact q11EdgeS003G026082F01AtanArgument_exact q11EdgeS003G026082F01LogValue_exact q11EdgeS003G026082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F01U = N3.frac (1232102031512924645509) (320910158181156205000) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (320910158181156205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320910158181156204999 rfl
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (1232102031512924645509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232102031512924645509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082F01LogValue.lo = N3.frac (2968317914085) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082F01LogValue.hi = N3.frac (371039739261) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2968317914085 : Int) * (2199023255552 : Int) = (2968317914085 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) = N3.frac (2968317914085) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (371039739261 : Int) * (274877906944 : Int) = (371039739261 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) = N3.frac (371039739261) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082F01AtanValue.lo = N3.frac (405664819285) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G026082F01AtanValue.hi = N3.frac (811329638571) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2968317914085 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (769294658533 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) - (1 : Rat)) = N3.frac (769294658533) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1232102031512924645509 : Int) * (769294658533 : Int) * (705688900783233404898545500160000 : Int) = (947849511610550970543006226978297 : Int) * 320910158181156205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) - (1 : Rat))) = N3.frac (947849511610550970543006226978297) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (405664819285 : Int) * (551319453736901097576988672 : Int) = (297652776772993281049609375 : Int) * 64182031636231241 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.lo) = N3.frac (297652776772993281049609375) (551319453736901097576988672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((947849511610550970543006226978297 : Int) * 551319453736901097576988672 + (297652776772993281049609375 : Int) * 705688900783233404898545500160000) * (705688900783233404898545500160000 : Int) = (1328845065879982370286506226978297 : Int) * 705688900783233404898545500160000 * 551319453736901097576988672 := rfl
  have hBridge57 : ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.lo)) = N3.frac (1328845065879982370286506226978297) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((371039739261 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (96161832317 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) - (1 : Rat)) = N3.frac (96161832317) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1232102031512924645509 : Int) * (96161832317 : Int) * (88211112597904175612318187520000 : Int) = (118481188951780909579693125114353 : Int) * 320910158181156205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) - (1 : Rat))) = N3.frac (118481188951780909579693125114353) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (811329638571 : Int) * (1102638907473802195153977344 : Int) = (595305553546720302770390625 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.hi) = N3.frac (595305553546720302770390625) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88211112597904175612318187520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((118481188951780909579693125114353 : Int) * 1102638907473802195153977344 + (595305553546720302770390625 : Int) * 88211112597904175612318187520000) * (88211112597904175612318187520000 : Int) = (166105633235518533801324375114353 : Int) * 88211112597904175612318187520000 * 1102638907473802195153977344 := rfl
  have hBridge77 : ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.hi)) = N3.frac (166105633235518533801324375114353) (88211112597904175612318187520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (705688900783233404898545500160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2070431602121 : Int) * 705688900783233404898545500160000 ≤ (1328845065879982370286506226978297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168023569117787753983398455017472 rfl
  have hInt80 : (1328845065879982370286506226978297 : Int) * 1099511627776 < ((2070431602121 : Int)+1) * 705688900783233404898545500160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 537665331665445650915147045142527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.lo))) = N3.frac (2070431602121) 1099511627776 := root129_rdn_cert (2070431602121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88211112597904175612318187520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2070431602128 : Int)-1) * 88211112597904175612318187520000 < (166105633235518533801324375114353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64293223875934443033876316028927 rfl
  have hInt84 : (166105633235518533801324375114353 : Int) * 1099511627776 ≤ (2070431602128 : Int) * 88211112597904175612318187520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23917888721969732578441871491072 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.hi))) = N3.frac (2070431602128) 1099511627776 := root129_rup_cert (2070431602128 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082F01.g.lo = N3.frac (2070431602121) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2070431602121 : Int) * 1099511627776 = (2070431602121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.lo))) = q11EdgeS003G026082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082F01.g.hi = N3.frac (129401975133) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2070431602128 : Int) * 68719476736 = (129401975133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F01AtanValue.hi))) = q11EdgeS003G026082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082F01.l.lo = N3.frac (2968317914085) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2968317914085 : Int) * 2199023255552 = (2968317914085 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.lo) = q11EdgeS003G026082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082F01.l.hi = N3.frac (371039739261) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (371039739261 : Int) * 274877906944 = (371039739261 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F01LogValue.hi) = q11EdgeS003G026082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082F01.a.lo = N3.frac (405664819285) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (405664819285 : Int) * 274877906944 = (405664819285 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G026082F01AtanValue.lo = q11EdgeS003G026082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082F01.a.hi = N3.frac (811329638571) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811329638571 : Int) * 549755813888 = (811329638571 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G026082F01AtanValue.hi = q11EdgeS003G026082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082F01_exact : edge (q11EdgeS003G026082X + frequencyEdge 1) q11EdgeS003G026082Y = q11EdgeS003G026082F01 := by
  rw [q11EdgeS003G026082F01U_exact]
  exact q11EdgeS003G026082F01AtU_exact

end Li2Lean.P0.Q11Data
end
