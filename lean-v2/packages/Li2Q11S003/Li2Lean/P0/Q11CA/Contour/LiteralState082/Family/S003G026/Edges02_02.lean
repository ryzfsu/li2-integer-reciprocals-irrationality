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
def q11EdgeS003G026082P02U : Rat := ((590281715150612235509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082P02LogArgument : Rat := ((362214912777961414450313131355018480489081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082P02AtanArgument : Rat := ((590281715150612235509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082P02U_exact : q11EdgeS003G026082X - pinnedEdge 2 = q11EdgeS003G026082P02U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (16 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (590281715150612235509 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 2) = N3.frac (590281715150612235509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P02U = N3.frac (590281715150612235509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (590281715150612235509 : Int) * 320910158181156205000 = (590281715150612235509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 2) = q11EdgeS003G026082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P02LogArgument_exact : q11EdgeS003G026082P02U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P02LogArgument := by
  have hBridge1 : q11EdgeS003G026082P02U = N3.frac (590281715150612235509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (590281715150612235509 : Int) * (590281715150612235509 : Int) * (102983329623854696771278350610002025000000 : Int) = (348432503241148522375156881355018480489081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082P02U * q11EdgeS003G026082P02U) = N3.frac (348432503241148522375156881355018480489081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02U ^ 2) = (q11EdgeS003G026082P02U * q11EdgeS003G026082P02U) := pow_two q11EdgeS003G026082P02U
  have hBridge8 : (q11EdgeS003G026082P02U ^ 2) = N3.frac (348432503241148522375156881355018480489081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((348432503241148522375156881355018480489081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P02U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P02LogArgument = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 = (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P02U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P02AtanArgument_exact : q11EdgeS003G026082P02U / q11EdgeS003G026082Y = q11EdgeS003G026082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P02U = N3.frac (590281715150612235509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (590281715150612235509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (590281715150612235509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P02U / q11EdgeS003G026082Y) = N3.frac (590281715150612235509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P02AtanArgument = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (590281715150612235509 : Int) * 117398507387500000000 = (590281715150612235509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P02U / q11EdgeS003G026082Y) = q11EdgeS003G026082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P02LogK : Int := 2
def q11EdgeS003G026082P02LogDown : Rat := ((966805768001 : Rat) / 1099511627776)
def q11EdgeS003G026082P02LogUp : Rat := ((483402884001 : Rat) / 549755813888)
def q11EdgeS003G026082P02LogY : Rat := ((-132705859775 : Rat) / 2066317395777)
theorem q11EdgeS003G026082P02LogK_exact : logRed q11EdgeS003G026082P02LogArgument = q11EdgeS003G026082P02LogK := by
  have hBridge1 : q11EdgeS003G026082P02LogArgument = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15893349869437895752178636619958550394679 : Int) * 362214912777961414450313131355018480489081 + (55900390458676575750706475072815705622940 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P02LogArgument.num = (362214912777961414450313131355018480489081 : Int) ∧ q11EdgeS003G026082P02LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-15893349869437895752178636619958550394679) (55900390458676575750706475072815705622940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 362214912777961414450313131355018480489081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (362214912777961414450313131355018480489081 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 362214912777961414450313131355018480489081 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (362214912777961414450313131355018480489081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P02LogArgument / pow2z (2 : Int)) = N3.frac (362214912777961414450313131355018480489081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (411933318495418787085113402440008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411933318495418787085113402440008099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (362214912777961414450313131355018480489081 : Int) * 3 ≤ (4 : Int) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 561088535647790904989514215694976958532757 rfl
  have hBridge42 : (q11EdgeS003G026082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (411933318495418787085113402440008100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411933318495418787085113402440008099999999 rfl
  have hInt45 : (2 : Int) * 411933318495418787085113402440008100000000 ≤ (362214912777961414450313131355018480489081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 262778101343046669180712589185039241467243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 362214912777961414450313131355018480489081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G026082P02LogDown_exact : rdn (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK) = q11EdgeS003G026082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogArgument = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362214912777961414450313131355018480489081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK) = N3.frac (362214912777961414450313131355018480489081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411933318495418787085113402440008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (966805768001 : Int) * 411933318495418787085113402440008100000000 ≤ (362214912777961414450313131355018480489081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74318613236196128873855579950738804313856 rfl
  have hInt18 : (362214912777961414450313131355018480489081 : Int) * 1099511627776 < ((966805768001 : Int)+1) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337614705259222658211257822489269295686143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK)) = N3.frac (966805768001) 1099511627776 := root129_rdn_cert (966805768001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P02LogDown = N3.frac (966805768001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (966805768001 : Int) * 1099511627776 = (966805768001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK)) = q11EdgeS003G026082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P02LogUp_exact : rup (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK) = q11EdgeS003G026082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G026082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogArgument = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (411933318495418787085113402440008100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362214912777961414450313131355018480489081 : Int) * 1 * (411933318495418787085113402440008100000000 : Int) = (362214912777961414450313131355018480489081 : Int) * 102983329623854696771278350610002025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK) = N3.frac (362214912777961414450313131355018480489081) (411933318495418787085113402440008100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (411933318495418787085113402440008100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((966805768002 : Int)-1) * 411933318495418787085113402440008100000000 < (362214912777961414450313131355018480489081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74318613236196128873855579950738804313855 rfl
  have hInt18 : (362214912777961414450313131355018480489081 : Int) * 1099511627776 ≤ (966805768002 : Int) * 411933318495418787085113402440008100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337614705259222658211257822489269295686144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK)) = N3.frac (966805768002) 1099511627776 := root129_rup_cert (966805768002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P02LogUp = N3.frac (483402884001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (966805768002 : Int) * 549755813888 = (483402884001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P02LogArgument / pow2z q11EdgeS003G026082P02LogK)) = q11EdgeS003G026082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P02LogY_exact : logCoordinate q11EdgeS003G026082P02LogDown = q11EdgeS003G026082P02LogY := by
  have hBridge1 : q11EdgeS003G026082P02LogDown = N3.frac (966805768001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((966805768001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-132705859775 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P02LogDown - (1 : Rat)) = N3.frac (-132705859775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((966805768001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2066317395777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P02LogDown + (1 : Rat)) = N3.frac (2066317395777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-132705859775 : Int) * 1099511627776 * (2066317395777 : Int) = (-132705859775 : Int) * 1099511627776 * (2066317395777 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P02LogDown - (1 : Rat)) / (q11EdgeS003G026082P02LogDown + (1 : Rat))) = N3.frac (-132705859775) (2066317395777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P02LogDown = ((q11EdgeS003G026082P02LogDown - (1 : Rat)) / (q11EdgeS003G026082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P02LogDown = N3.frac (-132705859775) (2066317395777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt23 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-132705859775 : Int) * 2066317395777 = (-132705859775 : Int) * 2066317395777 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P02LogDown = q11EdgeS003G026082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P02LogH0 : Rat := ((109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348 : Rat) / 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973)
def q11EdgeS003G026082P02LogH1 : Rat := ((8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679 : Rat) / 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037)
def q11EdgeS003G026082P02LogH2 : Rat := ((6011109624745953989437283357061495927971729985165595550000303532034788242528 : Rat) / 29966976069265125452536443449052940219613533244436256943464488786220562603265)
def q11EdgeS003G026082P02LogH3 : Rat := ((201176157907485599088625014252803131768647500407351 : Rat) / 1403714715824735895752632200719197469606649667098957)
def q11EdgeS003G026082P02LogH4 : Rat := ((5236093443107185944358516 : Rat) / 46966343380997075831771019)
def q11EdgeS003G026082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P02LogP1 : Rat := ((17610845218621963050625 : Rat) / 4269667580090643257433729)
def q11EdgeS003G026082P02LogP2 : Rat := ((310141869314260057556130784358842756312890625 : Rat) / 18230061244477089555228989619729837267618826845441)
def q11EdgeS003G026082P02LogP3 : Rat := ((5461860456307514456986027852520714335838109050449330180136962890625 : Rat) / 77836301478610715461133619348189455115879307128405862190816853990183279489)
def q11EdgeS003G026082P02LogP4 : Rat := ((96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625 : Rat) / 332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481)
def q11EdgeS003G026082P02LogP5 : Rat := ((1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625 : Rat) / 1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649)
def q11EdgeS003G026082P02LogP6 : Rat := ((29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625 : Rat) / 6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121)
theorem q11EdgeS003G026082P02LogH6_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 6 0 = q11EdgeS003G026082P02LogH6 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P02LogH5_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 5 1 = q11EdgeS003G026082P02LogH5 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4269667580090643257433729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH6)) = q11EdgeS003G026082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 5 0 q11EdgeS003G026082P02LogH6 q11EdgeS003G026082P02LogH5 q11EdgeS003G026082P02LogH6_exact hBridge32
theorem q11EdgeS003G026082P02LogH4_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 4 2 = q11EdgeS003G026082P02LogH4 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH4 = N3.frac (5236093443107185944358516) (46966343380997075831771019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (1 : Int) * (46966343380997075831771019 : Int) = (17610845218621963050625 : Int) * 4269667580090643257433729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH5) = N3.frac (17610845218621963050625) (46966343380997075831771019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46966343380997075831771019 + (17610845218621963050625 : Int) * 9) * (46966343380997075831771019 : Int) = (5236093443107185944358516 : Int) * 9 * 46966343380997075831771019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH5)) = N3.frac (5236093443107185944358516) (46966343380997075831771019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5236093443107185944358516 : Int) * 46966343380997075831771019 = (5236093443107185944358516 : Int) * 46966343380997075831771019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH5)) = q11EdgeS003G026082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 4 1 q11EdgeS003G026082P02LogH5 q11EdgeS003G026082P02LogH4 q11EdgeS003G026082P02LogH5_exact hBridge32
theorem q11EdgeS003G026082P02LogH3_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 3 3 = q11EdgeS003G026082P02LogH3 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH3 = N3.frac (201176157907485599088625014252803131768647500407351) (1403714715824735895752632200719197469606649667098957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH4 = N3.frac (5236093443107185944358516) (46966343380997075831771019) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46966343380997075831771019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200530673689247985107518885817028209943807095299851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (5236093443107185944358516 : Int) * (200530673689247985107518885817028209943807095299851 : Int) = (92212031176801997300875490824988832120057872500 : Int) * 4269667580090643257433729 * 46966343380997075831771019 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH4) = N3.frac (92212031176801997300875490824988832120057872500) (200530673689247985107518885817028209943807095299851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200530673689247985107518885817028209943807095299851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1403714715824735895752632200719197469606649667098957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200530673689247985107518885817028209943807095299851 + (92212031176801997300875490824988832120057872500 : Int) * 7) * (1403714715824735895752632200719197469606649667098957 : Int) = (201176157907485599088625014252803131768647500407351 : Int) * 7 * 200530673689247985107518885817028209943807095299851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH4)) = N3.frac (201176157907485599088625014252803131768647500407351) (1403714715824735895752632200719197469606649667098957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1403714715824735895752632200719197469606649667098957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1403714715824735895752632200719197469606649667098957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201176157907485599088625014252803131768647500407351 : Int) * 1403714715824735895752632200719197469606649667098957 = (201176157907485599088625014252803131768647500407351 : Int) * 1403714715824735895752632200719197469606649667098957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH4)) = q11EdgeS003G026082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 3 2 q11EdgeS003G026082P02LogH4 q11EdgeS003G026082P02LogH3 q11EdgeS003G026082P02LogH4_exact hBridge32
theorem q11EdgeS003G026082P02LogH2_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 2 4 = q11EdgeS003G026082P02LogH2 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH2 = N3.frac (6011109624745953989437283357061495927971729985165595550000303532034788242528) (29966976069265125452536443449052940219613533244436256943464488786220562603265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH3 = N3.frac (201176157907485599088625014252803131768647500407351) (1403714715824735895752632200719197469606649667098957) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1403714715824735895752632200719197469606649667098957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5993395213853025090507288689810588043922706648887251388692897757244112520653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (201176157907485599088625014252803131768647500407351 : Int) * (5993395213853025090507288689810588043922706648887251388692897757244112520653 : Int) = (3542882178585779785998933450181576809804667255668832261481154958135144375 : Int) * 4269667580090643257433729 * 1403714715824735895752632200719197469606649667098957 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH3) = N3.frac (3542882178585779785998933450181576809804667255668832261481154958135144375) (5993395213853025090507288689810588043922706648887251388692897757244112520653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5993395213853025090507288689810588043922706648887251388692897757244112520653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29966976069265125452536443449052940219613533244436256943464488786220562603265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5993395213853025090507288689810588043922706648887251388692897757244112520653 + (3542882178585779785998933450181576809804667255668832261481154958135144375 : Int) * 5) * (29966976069265125452536443449052940219613533244436256943464488786220562603265 : Int) = (6011109624745953989437283357061495927971729985165595550000303532034788242528 : Int) * 5 * 5993395213853025090507288689810588043922706648887251388692897757244112520653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH3)) = N3.frac (6011109624745953989437283357061495927971729985165595550000303532034788242528) (29966976069265125452536443449052940219613533244436256943464488786220562603265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29966976069265125452536443449052940219613533244436256943464488786220562603265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29966976069265125452536443449052940219613533244436256943464488786220562603265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6011109624745953989437283357061495927971729985165595550000303532034788242528 : Int) * 29966976069265125452536443449052940219613533244436256943464488786220562603265 = (6011109624745953989437283357061495927971729985165595550000303532034788242528 : Int) * 29966976069265125452536443449052940219613533244436256943464488786220562603265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH3)) = q11EdgeS003G026082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 2 3 q11EdgeS003G026082P02LogH3 q11EdgeS003G026082P02LogH2 q11EdgeS003G026082P02LogH3_exact hBridge32
theorem q11EdgeS003G026082P02LogH1_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 1 5 = q11EdgeS003G026082P02LogH1 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH1 = N3.frac (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679) (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH2 = N3.frac (6011109624745953989437283357061495927971729985165595550000303532034788242528) (29966976069265125452536443449052940219613533244436256943464488786220562603265) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29966976069265125452536443449052940219613533244436256943464488786220562603265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (6011109624745953989437283357061495927971729985165595550000303532034788242528 : Int) * (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) = (21172144238713949271915579330702746775783584518305610356035461031951294767005434468010519448396000 : Int) * 4269667580090643257433729 * 29966976069265125452536443449052940219613533244436256943464488786220562603265 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH2) = N3.frac (21172144238713949271915579330702746775783584518305610356035461031951294767005434468010519448396000) (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 + (21172144238713949271915579330702746775783584518305610356035461031951294767005434468010519448396000 : Int) * 3) * (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) = (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679 : Int) * 3 * 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH2)) = N3.frac (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679) (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679 : Int) * 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 = (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679 : Int) * 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH2)) = q11EdgeS003G026082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 1 4 q11EdgeS003G026082P02LogH2 q11EdgeS003G026082P02LogH1 q11EdgeS003G026082P02LogH2_exact hBridge32
theorem q11EdgeS003G026082P02LogH0_exact : hsum (q11EdgeS003G026082P02LogY ^ 2) 0 6 = q11EdgeS003G026082P02LogH0 := by
  have hBridge1 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt2 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge6 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge8 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P02LogH0 = N3.frac (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348) (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P02LogH1 = N3.frac (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679) (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037) := rfl
  have hInt19 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17610845218621963050625 : Int) * (8551107223991610275650880678930870500254692529229508963097799345739955714218731462480743641545497679 : Int) * (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) = (150592225769556377430321270958488233006523335090267051552210000449707115592581273536023033485717624975261458248164696999375 : Int) * 4269667580090643257433729 * 25589805239258688979136895298800503260436726834133610058225291654124013258355178084038199366291305037 := rfl
  have hBridge23 : ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH1) = N3.frac (150592225769556377430321270958488233006523335090267051552210000449707115592581273536023033485717624975261458248164696999375) (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 + (150592225769556377430321270958488233006523335090267051552210000449707115592581273536023033485717624975261458248164696999375 : Int) * 1) * (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) = (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348 : Int) * 1 * 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH1)) = N3.frac (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348) (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348 : Int) * 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 = (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348 : Int) * 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P02LogY ^ 2) * q11EdgeS003G026082P02LogH1)) = q11EdgeS003G026082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 0 5 q11EdgeS003G026082P02LogH1 q11EdgeS003G026082P02LogH0 q11EdgeS003G026082P02LogH1_exact hBridge32
theorem q11EdgeS003G026082P02LogP0_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P02LogP0 := by
  have hBridge1 : q11EdgeS003G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P02LogP1_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P02LogP1 := by
  have hBridge1 : q11EdgeS003G026082P02LogP1 = N3.frac (17610845218621963050625) (4269667580090643257433729) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17610845218621963050625 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 1 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP0 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17610845218621963050625 : Int) * 4269667580090643257433729 = (17610845218621963050625 : Int) * 4269667580090643257433729 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP0 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 0 q11EdgeS003G026082P02LogP0 q11EdgeS003G026082P02LogP1 q11EdgeS003G026082P02LogP0_exact hBridge19
theorem q11EdgeS003G026082P02LogP2_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P02LogP2 := by
  have hBridge1 : q11EdgeS003G026082P02LogP2 = N3.frac (310141869314260057556130784358842756312890625) (18230061244477089555228989619729837267618826845441) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP1 = N3.frac (17610845218621963050625) (4269667580090643257433729) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18230061244477089555228989619729837267618826845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17610845218621963050625 : Int) * (17610845218621963050625 : Int) * (18230061244477089555228989619729837267618826845441 : Int) = (310141869314260057556130784358842756312890625 : Int) * 4269667580090643257433729 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP1 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (310141869314260057556130784358842756312890625) (18230061244477089555228989619729837267618826845441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18230061244477089555228989619729837267618826845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18230061244477089555228989619729837267618826845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310141869314260057556130784358842756312890625 : Int) * 18230061244477089555228989619729837267618826845441 = (310141869314260057556130784358842756312890625 : Int) * 18230061244477089555228989619729837267618826845441 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP1 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 1 q11EdgeS003G026082P02LogP1 q11EdgeS003G026082P02LogP2 q11EdgeS003G026082P02LogP1_exact hBridge19
theorem q11EdgeS003G026082P02LogP3_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P02LogP3 := by
  have hBridge1 : q11EdgeS003G026082P02LogP3 = N3.frac (5461860456307514456986027852520714335838109050449330180136962890625) (77836301478610715461133619348189455115879307128405862190816853990183279489) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP2 = N3.frac (310141869314260057556130784358842756312890625) (18230061244477089555228989619729837267618826845441) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (18230061244477089555228989619729837267618826845441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77836301478610715461133619348189455115879307128405862190816853990183279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (310141869314260057556130784358842756312890625 : Int) * (17610845218621963050625 : Int) * (77836301478610715461133619348189455115879307128405862190816853990183279489 : Int) = (5461860456307514456986027852520714335838109050449330180136962890625 : Int) * 18230061244477089555228989619729837267618826845441 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP2 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (5461860456307514456986027852520714335838109050449330180136962890625) (77836301478610715461133619348189455115879307128405862190816853990183279489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77836301478610715461133619348189455115879307128405862190816853990183279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77836301478610715461133619348189455115879307128405862190816853990183279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5461860456307514456986027852520714335838109050449330180136962890625 : Int) * 77836301478610715461133619348189455115879307128405862190816853990183279489 = (5461860456307514456986027852520714335838109050449330180136962890625 : Int) * 77836301478610715461133619348189455115879307128405862190816853990183279489 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP2 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 2 q11EdgeS003G026082P02LogP2 q11EdgeS003G026082P02LogP3 q11EdgeS003G026082P02LogP2_exact hBridge19
theorem q11EdgeS003G026082P02LogP4_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P02LogP4 := by
  have hBridge1 : q11EdgeS003G026082P02LogP4 = N3.frac (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625) (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP3 = N3.frac (5461860456307514456986027852520714335838109050449330180136962890625) (77836301478610715461133619348189455115879307128405862190816853990183279489) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (77836301478610715461133619348189455115879307128405862190816853990183279489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5461860456307514456986027852520714335838109050449330180136962890625 : Int) * (17610845218621963050625 : Int) * (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 : Int) = (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625 : Int) * 77836301478610715461133619348189455115879307128405862190816853990183279489 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP3 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625) (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625 : Int) * 332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 = (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625 : Int) * 332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP3 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 3 q11EdgeS003G026082P02LogP3 q11EdgeS003G026082P02LogP4 q11EdgeS003G026082P02LogP3_exact hBridge19
theorem q11EdgeS003G026082P02LogP5_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P02LogP5 := by
  have hBridge1 : q11EdgeS003G026082P02LogP5 = N3.frac (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625) (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP4 = N3.frac (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625) (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96187979101743564303771331514157551533393609877590148225316998933232604501025543212890625 : Int) * (17610845218621963050625 : Int) * (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 : Int) = (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625 : Int) * 332335132977385571157622016867539003382295153690046883873055735767844328030586728364132459302484481 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP4 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625) (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625 : Int) * 1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 = (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625 : Int) * 1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP4 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 4 q11EdgeS003G026082P02LogP4 q11EdgeS003G026082P02LogP5 q11EdgeS003G026082P02LogP4_exact hBridge19
theorem q11EdgeS003G026082P02LogP6_exact : (q11EdgeS003G026082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P02LogP6 := by
  have hBridge1 : q11EdgeS003G026082P02LogP6 = N3.frac (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625) (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121) := rfl
  have hBridge2 : q11EdgeS003G026082P02LogP5 = N3.frac (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625) (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649) := rfl
  have hBridge3 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hInt4 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge8 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge10 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge9.trans hBridge8
  have hInt11 : (1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1693951611852849953796921027472428687261417052953106163396082158611094604772754185174759172036018466949462890625 : Int) * (17610845218621963050625 : Int) * (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 : Int) = (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625 : Int) * 1418960542998655985344223515719225023503302876296556622016591823292796225206986799455122925541765001176069928990601908459649 * 4269667580090643257433729 := rfl
  have hBridge15 : (q11EdgeS003G026082P02LogP5 * (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625) (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625 : Int) * 6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 = (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625 : Int) * 6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 := rfl
  have hBridge19 : (q11EdgeS003G026082P02LogP5 * (q11EdgeS003G026082P02LogY ^ 2)) = q11EdgeS003G026082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02LogY ^ 2) 5 q11EdgeS003G026082P02LogP5 q11EdgeS003G026082P02LogP6 q11EdgeS003G026082P02LogP5_exact hBridge19
def q11EdgeS003G026082P02LogPositive : QI := ⟨((691411719113 : Rat) / 549755813888), ((345705859557 : Rat) / 274877906944)⟩
theorem q11EdgeS003G026082P02LogPositive_exact : logPos q11EdgeS003G026082P02LogArgument q11EdgeS003G026082P02LogK = q11EdgeS003G026082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P02LogArgument q11EdgeS003G026082P02LogK q11EdgeS003G026082P02LogDown q11EdgeS003G026082P02LogUp q11EdgeS003G026082P02LogY q11EdgeS003G026082P02LogH0 q11EdgeS003G026082P02LogP6 q11EdgeS003G026082P02LogPositive
    q11EdgeS003G026082P02LogDown_exact q11EdgeS003G026082P02LogUp_exact q11EdgeS003G026082P02LogY_exact q11EdgeS003G026082P02LogH0_exact q11EdgeS003G026082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02LogDown = N3.frac (966805768001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P02LogUp = N3.frac (483402884001) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082P02LogY = N3.frac (-132705859775) (2066317395777) := rfl
  have hBridge7 : q11EdgeS003G026082P02LogH0 = N3.frac (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348) (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973) := rfl
  have hBridge8 : q11EdgeS003G026082P02LogP6 = N3.frac (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625) (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (966805768001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966805768000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2066317395777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2066317395776 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-132705859775 : Int) * 1 < (0 : Int) * 2066317395777 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132705859774 rfl
  have hBridge16 : q11EdgeS003G026082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082P02LogY) = N3.frac (132705859775) (2066317395777) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-132705859775) (2066317395777))
  have hInt18 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-132705859775 : Int) * (109410554036666067248935531981338815042760844809925126946829780393995016456530564831580488300201622715532645990524511648392348 : Int) * (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) = (-14519421641894867328837958725130576705829281300206460424855066717759546905929162519541266771992584648314930033253261821511909037871001700 : Int) * 2066317395777 * 109259961810896510871505210710380326809754321474834859895277570393545309340937983558044465266715905090557384532276346951392973 := rfl
  have hBridge22 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0) = N3.frac (-14519421641894867328837958725130576705829281300206460424855066717759546905929162519541266771992584648314930033253261821511909037871001700) (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14519421641894867328837958725130576705829281300206460424855066717759546905929162519541266771992584648314930033253261821511909037871001700 : Int) * (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) = (-29038843283789734657675917450261153411658562600412920849710133435519093811858325039082533543985169296629860066506523643023818075742003400 : Int) * 1 * 225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) = N3.frac (-29038843283789734657675917450261153411658562600412920849710133435519093811858325039082533543985169296629860066506523643023818075742003400) (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12518762923464082092445184933535067079768707843625671630002370754487216769067086921654475770566086234632552169665022311152251702405389813816365317284116754366017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132705859775 : Int) * (29831919644175730040615162085650390677882705202309737483005331197366629911750749532029334937046684505825860833114461958408355712890625 : Int) * (12518762923464082092445184933535067079768707843625671630002370754487216769067086921654475770566086234632552169665022311152251702405389813816365317284116754366017 : Int) = (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 2066317395777 * 6058489827869176649984517347828404213044936288739782947842608373344071888326112196536528016721847306347472728231587094254853587083783213591088101121 := rfl
  have hBridge32 : ((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) = N3.frac (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375) (12518762923464082092445184933535067079768707843625671630002370754487216769067086921654475770566086234632552169665022311152251702405389813816365317284116754366017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2066317395777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-132705859775 : Int) * (-132705859775 : Int) * (4269667580090643257433729 : Int) = (17610845218621963050625 : Int) * 2066317395777 * 2066317395777 := rfl
  have hBridge37 : (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) = N3.frac (17610845218621963050625) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082P02LogY ^ 2) = (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogY) := pow_two q11EdgeS003G026082P02LogY
  have hBridge39 : (q11EdgeS003G026082P02LogY ^ 2) = N3.frac (17610845218621963050625) (4269667580090643257433729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4269667580090643257433729 - (17610845218621963050625 : Int) * 1) * (4269667580090643257433729 : Int) = (4252056734872021294383104 : Int) * 1 * 4269667580090643257433729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2)) = N3.frac (4252056734872021294383104) (4269667580090643257433729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12518762923464082092445184933535067079768707843625671630002370754487216769067086921654475770566086234632552169665022311152251702405389813816365317284116754366017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4269667580090643257433729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12467127522806247053873890654520502800550494799926987009572193640165848858779657180207617121559744361912793142905316206830641967333628510577713489653540052795392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4252056734872021294383104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 4269667580090643257433729 * (12467127522806247053873890654520502800550494799926987009572193640165848858779657180207617121559744361912793142905316206830641967333628510577713489653540052795392 : Int) = (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 12518762923464082092445184933535067079768707843625671630002370754487216769067086921654475770566086234632552169665022311152251702405389813816365317284116754366017 * (4252056734872021294383104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))) = N3.frac (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375) (12467127522806247053873890654520502800550494799926987009572193640165848858779657180207617121559744361912793142905316206830641967333628510577713489653540052795392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12467127522806247053873890654520502800550494799926987009572193640165848858779657180207617121559744361912793142905316206830641967333628510577713489653540052795392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * (6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 : Int) = (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 1 * 12467127522806247053873890654520502800550494799926987009572193640165848858779657180207617121559744361912793142905316206830641967333628510577713489653540052795392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2)))) = N3.frac (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375) (6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G026082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G026082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((483402884001 : Int) * 1099511627776 - (966805768001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (966805768001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (966805768001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (966805768001 : Int) = (1 : Int) * 1099511627776 * (966805768001 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) / q11EdgeS003G026082P02LogDown) = N3.frac (1) (966805768001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29038843283789734657675917450261153411658562600412920849710133435519093811858325039082533543985169296629860066506523643023818075742003400 : Int) * 6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 - (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021) * (479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592 : Int) = (-61737404578865956832513224287782734814347120510070030246964775085530157001479062419798999649117869211379121440862975938822922416789742011850939692679701517698675 : Int) * 225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 * 6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) = N3.frac (-61737404578865956832513224287782734814347120510070030246964775085530157001479062419798999649117869211379121440862975938822922416789742011850939692679701517698675) (479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-61737404578865956832513224287782734814347120510070030246964775085530157001479062419798999649117869211379121440862975938822922416789742011850939692679701517698675 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592) * (228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000 : Int) = (287848604161236925002697399355945469342000657869353860126967883746243281392670669783458694926995020557120181689296475632933073667222302720819774023212691944288151931075491080689 : Int) * 479984409628040511574144790199039357821194049797188999868529455146385181063016801437993259180050157933642536001854673962979715742344697657241969351661292032622592 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogK : Rat) * L2.lo)) = N3.frac (287848604161236925002697399355945469342000657869353860126967883746243281392670669783458694926995020557120181689296475632933073667222302720819774023212691944288151931075491080689) (228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29038843283789734657675917450261153411658562600412920849710133435519093811858325039082533543985169296629860066506523643023818075742003400 : Int) * 6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 + (3958870545119052326228130754477217284973069470475379028536766927455168838333115592148631793342225766658791858287952465177111135423183441162109375 : Int) * 225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021) * (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) = (-20579134859621782388816425317908165227403643672869381464755440625719920779790744774599298783105559440694315579364970161625582024036701578912028174143254184284975 : Int) * 225765759751786151285664415671158725074745724071052433539946608196150340607620846400120083988688938724026032160109642434297241171897675021 * 6233563761403123526936945327260251400275247399963493504786096820082924429389828590103808560779872180956396571452658103415320983666814255288856744826770026397696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) = N3.frac (-20579134859621782388816425317908165227403643672869381464755440625719920779790744774599298783105559440694315579364970161625582024036701578912028174143254184284975) (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (966805768001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20579134859621782388816425317908165227403643672869381464755440625719920779790744774599298783105559440694315579364970161625582024036701578912028174143254184284975 : Int) * 966805768001 + (1 : Int) * 159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864) * (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) = (-20579134859456294336815910826625795176171459930640715772527001554597952277725491865200430763281541505128800106172583639585208238431656590397668668483754474296111 : Int) * 159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 * 966805768001 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) / q11EdgeS003G026082P02LogDown)) = N3.frac (-20579134859456294336815910826625795176171459930640715772527001554597952277725491865200430763281541505128800106172583639585208238431656590397668668483754474296111) (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20579134859456294336815910826625795176171459930640715772527001554597952277725491865200430763281541505128800106172583639585208238431656590397668668483754474296111 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864) * (76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000 : Int) = (95949534720491316090628674361114690022547466588112059929850436823452674266058878296567669980515915497187679753426998107034594866571596174900773978398906521236517006121023631877 : Int) * 159994803209346837191381596733013119273731349932396333289509818382128393687672267145997753060016719311214178667284891320993238580781565885747323117220430677540864 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) / q11EdgeS003G026082P02LogDown)) + ((q11EdgeS003G026082P02LogK : Rat) * L2.hi)) = N3.frac (95949534720491316090628674361114690022547466588112059929850436823452674266058878296567669980515915497187679753426998107034594866571596174900773978398906521236517006121023631877) (76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1382823438226 : Int) * 228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000 ≤ (287848604161236925002697399355945469342000657869353860126967883746243281392670669783458694926995020557120181689296475632933073667222302720819774023212691944288151931075491080689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183210428643523145180201211629700178315850782150607118944160010540151966711356731901650093185849360523068460657847640702474731403367082617538307679214317631610956466931749617664 rfl
  have hInt115 : (287848604161236925002697399355945469342000657869353860126967883746243281392670669783458694926995020557120181689296475632933073667222302720819774023212691944288151931075491080689 : Int) * 1099511627776 < ((1382823438226 : Int)+1) * 228874401868839507853577036952514342222783112429232120451225974629585829288013840407368306722664908377476947785308205586900575514957760647412285495596548096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45663973225316362673375825322814163906932330278625001507065964089433862576657108505718213536815547854408487127460564884425844111590678029873977816382230464389043533068250382335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogK : Rat) * L2.lo))) = N3.frac (1382823438226) 1099511627776 := root129_rdn_cert (1382823438226 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1382823438228 : Int)-1) * 76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000 < (95949534720491316090628674361114690022547466588112059929850436823452674266058878296567669980515915497187679753426998107034594866571596174900773978398906521236517006121023631877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71648622433685446206612049504077416419044269556283199108117543758578640089295491697088869073487147891901707533003322755848690334627159131331402575394170428832849140443672215551 rfl
  have hInt119 : (95949534720491316090628674361114690022547466588112059929850436823452674266058878296567669980515915497187679753426998107034594866571596174900773978398906521236517006121023631877 : Int) * 1099511627776 ≤ (1382823438228 : Int) * 76291467289613169284525678984171447407594370809744040150408658209861943096004613469122768907554969459158982595102735195633525171652586882470761831865516032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4642844855927723077913629480094030988550101253460841042291114451283303006709121772033899834067821567257275062099412439784834837025427751139359256471345603167150859556327784448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) / q11EdgeS003G026082P02LogDown)) + ((q11EdgeS003G026082P02LogK : Rat) * L2.hi))) = N3.frac (1382823438228) 1099511627776 := root129_rup_cert (1382823438228 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082P02LogPositive.lo = N3.frac (691411719113) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G026082P02LogPositive.hi = N3.frac (345705859557) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1382823438226 : Int) * 549755813888 = (691411719113 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogK : Rat) * L2.lo))) = q11EdgeS003G026082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1382823438228 : Int) * 274877906944 = (345705859557 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082P02LogY * q11EdgeS003G026082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082P02LogY) * q11EdgeS003G026082P02LogP6) / ((1 : Rat) - (q11EdgeS003G026082P02LogY ^ 2))))) + ((q11EdgeS003G026082P02LogUp - q11EdgeS003G026082P02LogDown) / q11EdgeS003G026082P02LogDown)) + ((q11EdgeS003G026082P02LogK : Rat) * L2.hi))) = q11EdgeS003G026082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082P02LogValue : QI := ⟨((691411719113 : Rat) / 549755813888), ((345705859557 : Rat) / 274877906944)⟩
theorem q11EdgeS003G026082P02LogValue_exact : logI q11EdgeS003G026082P02LogArgument = q11EdgeS003G026082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P02LogArgument q11EdgeS003G026082P02LogK q11EdgeS003G026082P02LogPositive q11EdgeS003G026082P02LogValue q11EdgeS003G026082P02LogK_exact q11EdgeS003G026082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02LogArgument = N3.frac (362214912777961414450313131355018480489081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (362214912777961414450313131355018480489081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 362214912777961414450313131355018480489080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P02LogPositive.lo = N3.frac (691411719113) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082P02LogPositive.hi = N3.frac (345705859557) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G026082P02LogValue.lo = N3.frac (691411719113) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082P02LogValue.hi = N3.frac (345705859557) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (691411719113 : Int) * 549755813888 = (691411719113 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082P02LogPositive.lo = q11EdgeS003G026082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (345705859557 : Int) * 274877906944 = (345705859557 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G026082P02LogPositive.hi = q11EdgeS003G026082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P02AtanMagnitude : Rat := ((590281715150612235509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082P02AtanReduced : Rat := ((117398507387500000000 : Rat) / 590281715150612235509)
def q11EdgeS003G026082P02AtanRatio : Rat := ((-120687685600612235509 : Rat) / 2478525367989948942036)
def q11EdgeS003G026082P02AtanDown : Rat := ((-53538896701 : Rat) / 1099511627776)
def q11EdgeS003G026082P02AtanUp : Rat := ((-13384724175 : Rat) / 274877906944)
def q11EdgeS003G026082P02AtanIndex : Nat := 1
theorem q11EdgeS003G026082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P02AtanArgument = q11EdgeS003G026082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P02AtanArgument = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (590281715150612235509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590281715150612235509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P02AtanMagnitude = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (590281715150612235509 : Int) * 117398507387500000000 = (590281715150612235509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082P02AtanArgument = q11EdgeS003G026082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P02AtanMagnitude = q11EdgeS003G026082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P02AtanMagnitude = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (590281715150612235509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472883207763112235508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (590281715150612235509 : Int) = (117398507387500000000 : Int) * 1 * (590281715150612235509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P02AtanMagnitude) = N3.frac (117398507387500000000) (590281715150612235509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P02AtanReduced = N3.frac (117398507387500000000) (590281715150612235509) := rfl
  have hInt14 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 590281715150612235509 = (117398507387500000000 : Int) * 590281715150612235509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P02AtanMagnitude) = q11EdgeS003G026082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P02AtanIndex_exact : atIdx q11EdgeS003G026082P02AtanReduced = q11EdgeS003G026082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P02AtanReduced = N3.frac (117398507387500000000) (590281715150612235509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (590281715150612235509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590281715150612235508 rfl
  have hInt12 : (1 : Int) * 590281715150612235509 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 348906343949387764491 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (590281715150612235509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590281715150612235508 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 590281715150612235509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831657086351836706526 rfl
  have hBridge25 : q11EdgeS003G026082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P02AtanIndex]
theorem q11EdgeS003G026082P02AtanRatio_exact : (q11EdgeS003G026082P02AtanReduced - (q11EdgeS003G026082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P02AtanReduced * ((q11EdgeS003G026082P02AtanIndex : Rat) / 4)) = q11EdgeS003G026082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P02AtanReduced = N3.frac (117398507387500000000) (590281715150612235509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2361126860602448942036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 590281715150612235509) * (2361126860602448942036 : Int) = (-120687685600612235509 : Int) * 590281715150612235509 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P02AtanReduced - ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-120687685600612235509) (2361126860602448942036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (590281715150612235509 : Int) = (29349626846875000000 : Int) * 590281715150612235509 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P02AtanReduced * ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (590281715150612235509) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 590281715150612235509 + (29349626846875000000 : Int) * 1) * (590281715150612235509 : Int) = (619631341997487235509 : Int) * 1 * 590281715150612235509 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P02AtanReduced * ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (619631341997487235509) (590281715150612235509) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2361126860602448942036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (590281715150612235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2478525367989948942036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619631341997487235509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-120687685600612235509 : Int) * 590281715150612235509 * (2478525367989948942036 : Int) = (-120687685600612235509 : Int) * 2361126860602448942036 * (619631341997487235509 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P02AtanReduced - ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P02AtanReduced * ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-120687685600612235509) (2478525367989948942036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P02AtanRatio = N3.frac (-120687685600612235509) (2478525367989948942036) := rfl
  have hInt35 : (2478525367989948942036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2478525367989948942036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-120687685600612235509 : Int) * 2478525367989948942036 = (-120687685600612235509 : Int) * 2478525367989948942036 := rfl
  have hBridge38 : ((q11EdgeS003G026082P02AtanReduced - ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P02AtanReduced * ((q11EdgeS003G026082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P02AtanDown_exact : rdn q11EdgeS003G026082P02AtanRatio = q11EdgeS003G026082P02AtanDown := by
  have hBridge1 : q11EdgeS003G026082P02AtanRatio = N3.frac (-120687685600612235509) (2478525367989948942036) := rfl
  have hInt2 : 0 < (2478525367989948942036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-53538896701 : Int) * 2478525367989948942036 ≤ (-120687685600612235509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374613127246782725252 rfl
  have hInt4 : (-120687685600612235509 : Int) * 1099511627776 < ((-53538896701 : Int)+1) * 2478525367989948942036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2103912240743166216783 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P02AtanRatio) = N3.frac (-53538896701) 1099511627776 := root129_rdn_cert (-53538896701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53538896701 : Int) * 1099511627776 = (-53538896701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P02AtanRatio) = q11EdgeS003G026082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P02AtanUp_exact : rup q11EdgeS003G026082P02AtanRatio = q11EdgeS003G026082P02AtanUp := by
  have hBridge1 : q11EdgeS003G026082P02AtanRatio = N3.frac (-120687685600612235509) (2478525367989948942036) := rfl
  have hInt2 : 0 < (2478525367989948942036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-53538896700 : Int)-1) * 2478525367989948942036 < (-120687685600612235509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374613127246782725251 rfl
  have hInt4 : (-120687685600612235509 : Int) * 1099511627776 ≤ (-53538896700 : Int) * 2478525367989948942036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2103912240743166216784 rfl
  have hBridge5 : (rup q11EdgeS003G026082P02AtanRatio) = N3.frac (-53538896700) 1099511627776 := root129_rup_cert (-53538896700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P02AtanUp = N3.frac (-13384724175) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53538896700 : Int) * 274877906944 = (-13384724175 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P02AtanRatio) = q11EdgeS003G026082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P02AtanH0 : Rat := ((8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G026082P02AtanH1 : Rat := ((2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G026082P02AtanH2 : Rat := ((1222355145007643795071487868184829098400875688264686352256993292009886356093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G026082P02AtanH3 : Rat := ((144422353068714519081612226521131269955475695530735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G026082P02AtanH4 : Rat := ((13272386294621277783617327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P02AtanP1 : Rat := ((2866413459960348683401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082P02AtanP2 : Rat := ((8216326123441857464789382181828034132926801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082P02AtanP3 : Rat := ((23551387791657573616072533705171049156215538815163000963056730201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082P02AtanP4 : Rat := ((67508014966753101190378345046358925594806027327393583916255372698757801148002424093601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082P02AtanP5 : Rat := ((193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082P02AtanP6 : Rat := ((554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082P02AtanH6_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 6 0 = q11EdgeS003G026082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P02AtanH5_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 5 1 = q11EdgeS003G026082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2866413459960348683401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH6)) = q11EdgeS003G026082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 5 0 q11EdgeS003G026082P02AtanH6 q11EdgeS003G026082P02AtanH5 q11EdgeS003G026082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e64b17da63a49f5c : q11EdgeS003G026082P02AtanH4 = N3.frac (13272386294621277783617327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanH4_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 4 2 = q11EdgeS003G026082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH4 = N3.frac (13272386294621277783617327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e64b17da63a49f5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2866413459960348683401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2866413459960348683401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH5) = N3.frac (-2866413459960348683401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2866413459960348683401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272386294621277783617327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH5)) = N3.frac (13272386294621277783617327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272386294621277783617327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272386294621277783617327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH5)) = q11EdgeS003G026082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 4 1 q11EdgeS003G026082P02AtanH5 q11EdgeS003G026082P02AtanH4 q11EdgeS003G026082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aed565afe9841a33 : q11EdgeS003G026082P02AtanH3 = N3.frac (144422353068714519081612226521131269955475695530735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanH3_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 3 3 = q11EdgeS003G026082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH3 = N3.frac (144422353068714519081612226521131269955475695530735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aed565afe9841a33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH4 = N3.frac (13272386294621277783617327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e64b17da63a49f5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2866413459960348683401 : Int) * (13272386294621277783617327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-38044146720695688650367416825821284351660889127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH4) = N3.frac (-38044146720695688650367416825821284351660889127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-38044146720695688650367416825821284351660889127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144422353068714519081612226521131269955475695530735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH4)) = N3.frac (144422353068714519081612226521131269955475695530735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144422353068714519081612226521131269955475695530735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144422353068714519081612226521131269955475695530735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH4)) = q11EdgeS003G026082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 3 2 q11EdgeS003G026082P02AtanH4 q11EdgeS003G026082P02AtanH3 q11EdgeS003G026082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9e988e7fd036b171 : q11EdgeS003G026082P02AtanH2 = N3.frac (1222355145007643795071487868184829098400875688264686352256993292009886356093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanH2_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 2 4 = q11EdgeS003G026082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH2 = N3.frac (1222355145007643795071487868184829098400875688264686352256993292009886356093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e988e7fd036b171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH3 = N3.frac (144422353068714519081612226521131269955475695530735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aed565afe9841a33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2866413459960348683401 : Int) * (144422353068714519081612226521131269955475695530735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-413974176755309065947459966002686613514130454023517144255961097179829735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH3) = N3.frac (-413974176755309065947459966002686613514130454023517144255961097179829735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-413974176755309065947459966002686613514130454023517144255961097179829735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222355145007643795071487868184829098400875688264686352256993292009886356093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH3)) = N3.frac (1222355145007643795071487868184829098400875688264686352256993292009886356093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222355145007643795071487868184829098400875688264686352256993292009886356093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222355145007643795071487868184829098400875688264686352256993292009886356093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH3)) = q11EdgeS003G026082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 2 3 q11EdgeS003G026082P02AtanH3 q11EdgeS003G026082P02AtanH2 q11EdgeS003G026082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a3c4b79b21ccd65 : q11EdgeS003G026082P02AtanH1 = N3.frac (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanH1_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 1 5 = q11EdgeS003G026082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH1 = N3.frac (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a3c4b79b21ccd65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH2 = N3.frac (1222355145007643795071487868184829098400875688264686352256993292009886356093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e988e7fd036b171
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2866413459960348683401 : Int) * (1222355145007643795071487868184829098400875688264686352256993292009886356093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3503775240501693986227279849198302454156550310599260156253521843882072224942024950836546004312293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH2) = N3.frac (-3503775240501693986227279849198302454156550310599260156253521843882072224942024950836546004312293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3503775240501693986227279849198302454156550310599260156253521843882072224942024950836546004312293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH2)) = N3.frac (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH2)) = q11EdgeS003G026082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 1 4 q11EdgeS003G026082P02AtanH2 q11EdgeS003G026082P02AtanH1 q11EdgeS003G026082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2df1a8dcf8156db6 : q11EdgeS003G026082P02AtanH0 = N3.frac (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanH0_exact : hsum (-q11EdgeS003G026082P02AtanDown ^ 2) 0 6 = q11EdgeS003G026082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge8 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (-2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P02AtanH0 = N3.frac (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2df1a8dcf8156db6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P02AtanH1 = N3.frac (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a3c4b79b21ccd65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2866413459960348683401 : Int) * (2463561251248149451180022790776634389911967173011334689132579535190781711051697810325684664407432987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7061585130014453939819761252787301490921431052511767863378574264217053208645019411878859698639350064054946827903586748787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH1) = N3.frac (-7061585130014453939819761252787301490921431052511767863378574264217053208645019411878859698639350064054946827903586748787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7061585130014453939819761252787301490921431052511767863378574264217053208645019411878859698639350064054946827903586748787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH1)) = N3.frac (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P02AtanDown ^ 2)) * q11EdgeS003G026082P02AtanH1)) = q11EdgeS003G026082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P02AtanDown ^ 2) 0 5 q11EdgeS003G026082P02AtanH1 q11EdgeS003G026082P02AtanH0 q11EdgeS003G026082P02AtanH1_exact hBridge33
theorem q11EdgeS003G026082P02AtanP0_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_74106f2594dfe4f4 : q11EdgeS003G026082P02AtanP1 = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP1_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP1 = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74106f2594dfe4f4
  have hBridge2 : q11EdgeS003G026082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP0 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2866413459960348683401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2866413459960348683401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP0 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 0 q11EdgeS003G026082P02AtanP0 q11EdgeS003G026082P02AtanP1 q11EdgeS003G026082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_14e47fea1ac50769 : q11EdgeS003G026082P02AtanP2 = N3.frac (8216326123441857464789382181828034132926801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP2_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP2 = N3.frac (8216326123441857464789382181828034132926801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14e47fea1ac50769
  have hBridge2 : q11EdgeS003G026082P02AtanP1 = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74106f2594dfe4f4
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2866413459960348683401 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8216326123441857464789382181828034132926801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP1 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (8216326123441857464789382181828034132926801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8216326123441857464789382181828034132926801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8216326123441857464789382181828034132926801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP1 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 1 q11EdgeS003G026082P02AtanP1 q11EdgeS003G026082P02AtanP2 q11EdgeS003G026082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4db8e4764cb09eae : q11EdgeS003G026082P02AtanP3 = N3.frac (23551387791657573616072533705171049156215538815163000963056730201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP3_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP3 = N3.frac (23551387791657573616072533705171049156215538815163000963056730201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4db8e4764cb09eae
  have hBridge2 : q11EdgeS003G026082P02AtanP2 = N3.frac (8216326123441857464789382181828034132926801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14e47fea1ac50769
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8216326123441857464789382181828034132926801 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (23551387791657573616072533705171049156215538815163000963056730201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP2 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (23551387791657573616072533705171049156215538815163000963056730201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23551387791657573616072533705171049156215538815163000963056730201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (23551387791657573616072533705171049156215538815163000963056730201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP2 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 2 q11EdgeS003G026082P02AtanP2 q11EdgeS003G026082P02AtanP3 q11EdgeS003G026082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_84c0141ec3b193c2 : q11EdgeS003G026082P02AtanP4 = N3.frac (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP4_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP4 = N3.frac (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84c0141ec3b193c2
  have hBridge2 : q11EdgeS003G026082P02AtanP3 = N3.frac (23551387791657573616072533705171049156215538815163000963056730201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4db8e4764cb09eae
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23551387791657573616072533705171049156215538815163000963056730201 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP3 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP3 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 3 q11EdgeS003G026082P02AtanP3 q11EdgeS003G026082P02AtanP4 q11EdgeS003G026082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_32c783c8646404a0 : q11EdgeS003G026082P02AtanP5 = N3.frac (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP5_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP5 = N3.frac (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32c783c8646404a0
  have hBridge2 : q11EdgeS003G026082P02AtanP4 = N3.frac (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_84c0141ec3b193c2
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67508014966753101190378345046358925594806027327393583916255372698757801148002424093601 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP4 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP4 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 4 q11EdgeS003G026082P02AtanP4 q11EdgeS003G026082P02AtanP5 q11EdgeS003G026082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b8f444a78c9dcb7a : q11EdgeS003G026082P02AtanP6 = N3.frac (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanP6_exact : (q11EdgeS003G026082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P02AtanP6 = N3.frac (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8f444a78c9dcb7a
  have hBridge2 : q11EdgeS003G026082P02AtanP5 = N3.frac (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32c783c8646404a0
  have hBridge3 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-53538896701 : Int) * (-53538896701 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2866413459960348683401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P02AtanDown ^ 2) = (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanDown) := pow_two q11EdgeS003G026082P02AtanDown
  have hBridge10 : (q11EdgeS003G026082P02AtanDown ^ 2) = N3.frac (2866413459960348683401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193505882755905760074425753059042772784063661729419657475641984279691170405224413907185676495305161139017001 : Int) * (2866413459960348683401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P02AtanP5 * (q11EdgeS003G026082P02AtanDown ^ 2)) = N3.frac (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P02AtanP5 * (q11EdgeS003G026082P02AtanDown ^ 2)) = q11EdgeS003G026082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P02AtanDown ^ 2) 5 q11EdgeS003G026082P02AtanP5 q11EdgeS003G026082P02AtanP6 q11EdgeS003G026082P02AtanP5_exact hBridge19
def q11EdgeS003G026082P02AtanSeries : QI := ⟨((-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029 : Rat) / (45045 * 2 ^ 520)), ((-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G026082P02AtanShifted : QI := ⟨((2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082P02AtanPositive : QI := ⟨((20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G026082P02AtanValue : QI := ⟨((1511248579991 : Rat) / 1099511627776), ((1511248579993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6c9d61c5b2ff00a9 : q11EdgeS003G026082P02AtanSeries.lo = N3.frac (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c3aae6a47b29615 : q11EdgeS003G026082P02AtanSeries.hi = N3.frac (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanSeries_exact : atser q11EdgeS003G026082P02AtanRatio = q11EdgeS003G026082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P02AtanRatio q11EdgeS003G026082P02AtanDown q11EdgeS003G026082P02AtanUp q11EdgeS003G026082P02AtanH0 q11EdgeS003G026082P02AtanP6 q11EdgeS003G026082P02AtanSeries
    q11EdgeS003G026082P02AtanDown_exact q11EdgeS003G026082P02AtanUp_exact q11EdgeS003G026082P02AtanH0_exact q11EdgeS003G026082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02AtanDown = N3.frac (-53538896701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P02AtanUp = N3.frac (-13384724175) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P02AtanH0 = N3.frac (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2df1a8dcf8156db6
  have hBridge7 : q11EdgeS003G026082P02AtanP6 = N3.frac (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b8f444a78c9dcb7a
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-53538896701 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53538896700 rfl
  have hBridge11 : q11EdgeS003G026082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-53538896701 : Int) * (8940434242441123809217940169737648843061509141100747704094856096149126957079709719979842289417038235861349544057666477799053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-478660985368138517696070930343582387679282298494560164763397415237188232046425039321066412135370155619148066997756853941994008402624153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) = N3.frac (-478660985368138517696070930343582387679282298494560164763397415237188232046425039321066412135370155619148066997756853941994008402624153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P02AtanDown) = N3.frac (53538896701) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-53538896701) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (53538896701 : Int) * (554667866913037402147941186409357589286298655754551655263765347169314358043238298780485801465870302836553925153791585441705500401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) = N3.frac (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat)) = N3.frac (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-478660985368138517696070930343582387679282298494560164763397415237188232046425039321066412135370155619148066997756853941994008402624153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) - (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat))) = N3.frac (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-478660985368138517696070930343582387679282298494560164763397415237188232046425039321066412135370155619148066997756853941994008402624153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29696305630021125223748018698993981072569528045078100281735295830401324172273063769935403599278424520629847885624933231446486243232653077101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7522653112698397342458723564778859445017455552307928567652724004285523648425747977763433605065435429771788789859372691829988367194051819957448703290281854141099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) + (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat))) = N3.frac (-7522653112698397342458723564778859445017455552307928567652724004285523648425747977763433605065435429771788789859372691829988367194051819957448703290281854141099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13384724175 : Int) * 1099511627776 - (-53538896701 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G026082P02AtanUp - q11EdgeS003G026082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7522653112698397342458723564778859445017455552307928567652724004285523648425747977763433605065435429771788789859372691829988367194051819957448703290281854141099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) + (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P02AtanUp - q11EdgeS003G026082P02AtanDown)) = N3.frac (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P02AtanSeries.lo = N3.frac (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c9d61c5b2ff00a9
  have hBridge53 : q11EdgeS003G026082P02AtanSeries.hi = N3.frac (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c3aae6a47b29615
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) - (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat))) = q11EdgeS003G026082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P02AtanDown * q11EdgeS003G026082P02AtanH0) + (((-q11EdgeS003G026082P02AtanDown) * q11EdgeS003G026082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P02AtanUp - q11EdgeS003G026082P02AtanDown)) = q11EdgeS003G026082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc50a5cead20dff5 : q11EdgeS003G026082P02AtanShifted.lo = N3.frac (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83bd933f52d32385 : q11EdgeS003G026082P02AtanShifted.hi = N3.frac (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanShifted_exact : atanS q11EdgeS003G026082P02AtanReduced = q11EdgeS003G026082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P02AtanReduced q11EdgeS003G026082P02AtanRatio q11EdgeS003G026082P02AtanIndex q11EdgeS003G026082P02AtanSeries q11EdgeS003G026082P02AtanShifted
    q11EdgeS003G026082P02AtanIndex_exact q11EdgeS003G026082P02AtanRatio_exact q11EdgeS003G026082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P02AtanSeries.lo = N3.frac (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c9d61c5b2ff00a9
  have hBridge9 : q11EdgeS003G026082P02AtanSeries.hi = N3.frac (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c3aae6a47b29615
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7522653112698397548254121580825257245591225136336217400559553356676758600851348082444610118917767355424135732858854619794834214574839113881598368892567678451029 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P02AtanSeries.lo) = N3.frac (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7522653112557778179009739694716275397801422376065482964316380378795072923179423107788297262707116241359293794018478287717624605865726365892975162478660013163179 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P02AtanSeries.hi) = N3.frac (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P02AtanShifted.lo = N3.frac (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc50a5cead20dff5
  have hBridge21 : q11EdgeS003G026082P02AtanShifted.hi = N3.frac (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83bd933f52d32385
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P02AtanSeries.lo) = q11EdgeS003G026082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P02AtanSeries.hi) = q11EdgeS003G026082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2d239c199e1eb9f9 : q11EdgeS003G026082P02AtanPositive.lo = N3.frac (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_14128884de9a3146 : q11EdgeS003G026082P02AtanPositive.hi = N3.frac (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P02AtanPositive_exact : atanP q11EdgeS003G026082P02AtanMagnitude = q11EdgeS003G026082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P02AtanMagnitude q11EdgeS003G026082P02AtanReduced q11EdgeS003G026082P02AtanShifted q11EdgeS003G026082P02AtanPositive
    q11EdgeS003G026082P02AtanReduced_exact q11EdgeS003G026082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02AtanMagnitude = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (590281715150612235509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472883207763112235508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P02AtanShifted.lo = N3.frac (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc50a5cead20dff5
  have hBridge24 : q11EdgeS003G026082P02AtanShifted.hi = N3.frac (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83bd933f52d32385
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2894791339944511180974871680906278498104860429542029137430078191467139131227358036732574187209027831381444461246814322438296426426261600656265095764759560634330572014666910533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P02AtanShifted.hi) = N3.frac (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2894791339931100672861620309836411825359998590079238095701574516866858286554382631881106515918935503220900767908995074953501626520890697332242290897648840809693407221235315899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P02AtanShifted.lo) = N3.frac (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P02AtanPositive.lo = N3.frac (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d239c199e1eb9f9
  have hBridge46 : q11EdgeS003G026082P02AtanPositive.hi = N3.frac (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14128884de9a3146
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P02AtanShifted.hi) = q11EdgeS003G026082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P02AtanShifted.lo) = q11EdgeS003G026082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P02AtanValue_exact : atanI q11EdgeS003G026082P02AtanArgument = q11EdgeS003G026082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P02AtanArgument q11EdgeS003G026082P02AtanMagnitude q11EdgeS003G026082P02AtanPositive q11EdgeS003G026082P02AtanValue
    q11EdgeS003G026082P02AtanMagnitude_exact q11EdgeS003G026082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02AtanArgument = N3.frac (590281715150612235509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (590281715150612235509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590281715150612235509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P02AtanPositive.lo = N3.frac (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d239c199e1eb9f9
  have hBridge10 : q11EdgeS003G026082P02AtanPositive.hi = N3.frac (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14128884de9a3146
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1511248579991 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9036536057218978254812851218991592739140250220123259268774210317864038876395465497535168705307307023952217344618694558316302170404825326774537828300781584072957197164899991552 rfl
  have hInt13 : (20266581638515985748998096946959119958824572384389897420457704135205478022957343615876031760490859520105232364751038771971932789033470494750838676213855383509154347717479101627 : Int) * 1099511627776 < ((1511248579991 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5708451936049192798661561770368327642019613876277726075453275649724995809509391034936521425574728251933951724033899781544716961706115426234180524225562607927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P02AtanPositive.lo) = N3.frac (1511248579991) 1099511627776 := root129_rdn_cert (1511248579991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1511248579993 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9036557749916505512310650628108090237425378931894292518662875918619823883260525256411864658962706949322561204163499439544635205447694455535838687976875149213317128443444330495 rfl
  have hInt17 : (20266581638529396257185073257995327486836806288799488064092007130287763794351456450565444605210476130928134508743268195836158434282104369774166576741520807098835104273542417221 : Int) * 1099511627776 ≤ (1511248579993 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5708430243351665541163762361251830143734485164506692825564610048969210802644331276059825471919328326563607864489094900316383926663246297472879664549469042786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G026082P02AtanPositive.hi) = N3.frac (1511248579993) 1099511627776 := root129_rup_cert (1511248579993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P02AtanValue.lo = N3.frac (1511248579991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P02AtanValue.hi = N3.frac (1511248579993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1511248579991 : Int) * 1099511627776 = (1511248579991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P02AtanPositive.lo) = q11EdgeS003G026082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1511248579993 : Int) * 1099511627776 = (1511248579993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P02AtanPositive.hi) = q11EdgeS003G026082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P02 : EV := ⟨⟨((-197798620075 : Rat) / 1099511627776), ((-197798620071 : Rat) / 1099511627776)⟩, ⟨((691411719113 : Rat) / 1099511627776), ((345705859557 : Rat) / 549755813888)⟩, ⟨((1511248579991 : Rat) / 1099511627776), ((1511248579993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P02AtU_exact : edge q11EdgeS003G026082P02U q11EdgeS003G026082Y = q11EdgeS003G026082P02 := by
  refine q11Edge082_exact q11EdgeS003G026082P02U q11EdgeS003G026082Y q11EdgeS003G026082P02LogArgument q11EdgeS003G026082P02AtanArgument q11EdgeS003G026082P02LogValue q11EdgeS003G026082P02AtanValue q11EdgeS003G026082P02
    q11EdgeS003G026082P02LogArgument_exact q11EdgeS003G026082P02AtanArgument_exact q11EdgeS003G026082P02LogValue_exact q11EdgeS003G026082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P02U = N3.frac (590281715150612235509) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (590281715150612235509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590281715150612235509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P02LogValue.lo = N3.frac (691411719113) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082P02LogValue.hi = N3.frac (345705859557) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (691411719113 : Int) * (1099511627776 : Int) = (691411719113 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) = N3.frac (691411719113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (345705859557 : Int) * (549755813888 : Int) = (345705859557 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) = N3.frac (345705859557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P02AtanValue.lo = N3.frac (1511248579991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P02AtanValue.hi = N3.frac (1511248579993) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((691411719113 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-408099908663 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) - (1 : Rat)) = N3.frac (-408099908663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (590281715150612235509 : Int) * (-408099908663 : Int) * (352844450391616702449272750080000 : Int) = (-240893914038403836599753145314467 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) - (1 : Rat))) = N3.frac (-240893914038403836599753145314467) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1511248579991 : Int) * (2205277814947604390307954688 : Int) = (1108864547390139363646953125 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.lo) = N3.frac (1108864547390139363646953125) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-240893914038403836599753145314467 : Int) * 2205277814947604390307954688 + (1108864547390139363646953125 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-63475586455981538416240645314467 : Int) * 352844450391616702449272750080000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.lo)) = N3.frac (-63475586455981538416240645314467) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((345705859557 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-204049954331 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) - (1 : Rat)) = N3.frac (-204049954331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (590281715150612235509 : Int) * (-204049954331 : Int) * (176422225195808351224636375040000 : Int) = (-120446957018906777442301266539479 : Int) * 320910158181156205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) - (1 : Rat))) = N3.frac (-120446957018906777442301266539479) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1511248579993 : Int) * (2205277814947604390307954688 : Int) = (1108864547391606844989296875 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.hi) = N3.frac (1108864547391606844989296875) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-120446957018906777442301266539479 : Int) * 2205277814947604390307954688 + (1108864547391606844989296875 : Int) * 176422225195808351224636375040000) * (176422225195808351224636375040000 : Int) = (-31737793227578229843157516539479 : Int) * 176422225195808351224636375040000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.hi)) = N3.frac (-31737793227578229843157516539479) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-197798620075 : Int) * 352844450391616702449272750080000 ≤ (-63475586455981538416240645314467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 331096816942593688882067284164608 rfl
  have hInt80 : (-63475586455981538416240645314467 : Int) * 1099511627776 < ((-197798620075 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21747633449023013567205465915391 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.lo))) = N3.frac (-197798620075) 1099511627776 := root129_rdn_cert (-197798620075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (176422225195808351224636375040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-197798620071 : Int)-1) * 176422225195808351224636375040000 < (-31737793227578229843157516539479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89873561575804086996065945911295 rfl
  have hInt84 : (-31737793227578229843157516539479 : Int) * 1099511627776 ≤ (-197798620071 : Int) * 176422225195808351224636375040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86548663620004264228570429128704 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.hi))) = N3.frac (-197798620071) 1099511627776 := root129_rup_cert (-197798620071 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P02.g.lo = N3.frac (-197798620075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-197798620075 : Int) * 1099511627776 = (-197798620075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.lo))) = q11EdgeS003G026082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P02.g.hi = N3.frac (-197798620071) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-197798620071 : Int) * 1099511627776 = (-197798620071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P02AtanValue.hi))) = q11EdgeS003G026082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P02.l.lo = N3.frac (691411719113) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (691411719113 : Int) * 1099511627776 = (691411719113 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.lo) = q11EdgeS003G026082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P02.l.hi = N3.frac (345705859557) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (345705859557 : Int) * 549755813888 = (345705859557 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P02LogValue.hi) = q11EdgeS003G026082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P02.a.lo = N3.frac (1511248579991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1511248579991 : Int) * 1099511627776 = (1511248579991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P02AtanValue.lo = q11EdgeS003G026082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P02.a.hi = N3.frac (1511248579993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1511248579993 : Int) * 1099511627776 = (1511248579993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P02AtanValue.hi = q11EdgeS003G026082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P02_exact : edge (q11EdgeS003G026082X - pinnedEdge 2) q11EdgeS003G026082Y = q11EdgeS003G026082P02 := by
  rw [q11EdgeS003G026082P02U_exact]
  exact q11EdgeS003G026082P02AtU_exact

end Li2Lean.P0.Q11Data
end
