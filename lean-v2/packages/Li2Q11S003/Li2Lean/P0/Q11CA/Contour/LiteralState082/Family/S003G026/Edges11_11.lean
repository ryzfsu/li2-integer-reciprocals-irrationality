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
def q11EdgeS003G026082F02U : Rat := ((1553012189694080850509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082F02LogArgument : Rat := ((2425629270875216655540832185445296805559081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082F02AtanArgument : Rat := ((1553012189694080850509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082F02U_exact : q11EdgeS003G026082X + frequencyEdge 2 = q11EdgeS003G026082F02U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 2 + (5 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (1553012189694080850509 : Int) * 320910158181156205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G026082X + frequencyEdge 2) = N3.frac (1553012189694080850509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082F02U = N3.frac (1553012189694080850509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1553012189694080850509 : Int) * 320910158181156205000 = (1553012189694080850509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X + frequencyEdge 2) = q11EdgeS003G026082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082F02LogArgument_exact : q11EdgeS003G026082F02U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082F02LogArgument := by
  have hBridge1 : q11EdgeS003G026082F02U = N3.frac (1553012189694080850509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1553012189694080850509 : Int) * (1553012189694080850509 : Int) * (102983329623854696771278350610002025000000 : Int) = (2411846861338403763465675935445296805559081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082F02U * q11EdgeS003G026082F02U) = N3.frac (2411846861338403763465675935445296805559081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02U ^ 2) = (q11EdgeS003G026082F02U * q11EdgeS003G026082F02U) := pow_two q11EdgeS003G026082F02U
  have hBridge8 : (q11EdgeS003G026082F02U ^ 2) = N3.frac (2411846861338403763465675935445296805559081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2411846861338403763465675935445296805559081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082F02U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082F02LogArgument = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 = (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082F02U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082F02AtanArgument_exact : q11EdgeS003G026082F02U / q11EdgeS003G026082Y = q11EdgeS003G026082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G026082F02U = N3.frac (1553012189694080850509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1553012189694080850509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (1553012189694080850509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082F02U / q11EdgeS003G026082Y) = N3.frac (1553012189694080850509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082F02AtanArgument = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1553012189694080850509 : Int) * 117398507387500000000 = (1553012189694080850509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082F02U / q11EdgeS003G026082Y) = q11EdgeS003G026082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082F02LogK : Int := 5
def q11EdgeS003G026082F02LogDown : Rat := ((25290497085 : Rat) / 34359738368)
def q11EdgeS003G026082F02LogUp : Rat := ((809295906721 : Rat) / 1099511627776)
def q11EdgeS003G026082F02LogY : Rat := ((-9069241283 : Rat) / 59650235453)
theorem q11EdgeS003G026082F02LogK_exact : logRed q11EdgeS003G026082F02LogArgument = q11EdgeS003G026082F02LogK := by
  have hBridge1 : q11EdgeS003G026082F02LogArgument = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10404255565328789777805519737915663264679 : Int) * 2425629270875216655540832185445296805559081 + (245057786858370407758247815469522963232091 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082F02LogArgument.num = (2425629270875216655540832185445296805559081 : Int) ∧ q11EdgeS003G026082F02LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-10404255565328789777805519737915663264679) (245057786858370407758247815469522963232091) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2425629270875216655540832185445296805559081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2425629270875216655540832185445296805559081 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2425629270875216655540832185445296805559081 = 140 := N3.log2 hInt5 hInt6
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
  have hInt21 : (2425629270875216655540832185445296805559081 : Int) * 1 * (1647733273981675148340453609760032400000000 : Int) = (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082F02LogArgument / pow2z (4 : Int)) = N3.frac (2425629270875216655540832185445296805559081) (1647733273981675148340453609760032400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (1647733273981675148340453609760032400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647733273981675148340453609760032399999999 rfl
  have hInt41 : (4 : Int) * 1647733273981675148340453609760032400000000 < (2425629270875216655540832185445296805559081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685954716698949373260682117295760816677242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G026082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G026082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2425629270875216655540832185445296805559081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G026082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G026082F02LogDown_exact : rdn (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK) = q11EdgeS003G026082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogArgument = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3295466547963350296680907219520064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2425629270875216655540832185445296805559081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK) = N3.frac (2425629270875216655540832185445296805559081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3295466547963350296680907219520064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (809295906720 : Int) * 3295466547963350296680907219520064800000000 ≤ (2425629270875216655540832185445296805559081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1693545429011271118924860534562660048633856 rfl
  have hInt18 : (2425629270875216655540832185445296805559081 : Int) * 1099511627776 < ((809295906720 : Int)+1) * 3295466547963350296680907219520064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1601921118952079177756046684957404751366143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK)) = N3.frac (809295906720) 1099511627776 := root129_rdn_cert (809295906720 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F02LogDown = N3.frac (25290497085) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809295906720 : Int) * 34359738368 = (25290497085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK)) = q11EdgeS003G026082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F02LogUp_exact : rup (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK) = q11EdgeS003G026082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G026082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogArgument = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3295466547963350296680907219520064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2425629270875216655540832185445296805559081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (2425629270875216655540832185445296805559081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK) = N3.frac (2425629270875216655540832185445296805559081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3295466547963350296680907219520064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((809295906721 : Int)-1) * 3295466547963350296680907219520064800000000 < (2425629270875216655540832185445296805559081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1693545429011271118924860534562660048633855 rfl
  have hInt18 : (2425629270875216655540832185445296805559081 : Int) * 1099511627776 ≤ (809295906721 : Int) * 3295466547963350296680907219520064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1601921118952079177756046684957404751366144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK)) = N3.frac (809295906721) 1099511627776 := root129_rup_cert (809295906721 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F02LogUp = N3.frac (809295906721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (809295906721 : Int) * 1099511627776 = (809295906721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082F02LogArgument / pow2z q11EdgeS003G026082F02LogK)) = q11EdgeS003G026082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F02LogY_exact : logCoordinate q11EdgeS003G026082F02LogDown = q11EdgeS003G026082F02LogY := by
  have hBridge1 : q11EdgeS003G026082F02LogDown = N3.frac (25290497085) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((25290497085 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-9069241283 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082F02LogDown - (1 : Rat)) = N3.frac (-9069241283) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((25290497085 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (59650235453 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082F02LogDown + (1 : Rat)) = N3.frac (59650235453) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9069241283 : Int) * 34359738368 * (59650235453 : Int) = (-9069241283 : Int) * 34359738368 * (59650235453 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082F02LogDown - (1 : Rat)) / (q11EdgeS003G026082F02LogDown + (1 : Rat))) = N3.frac (-9069241283) (59650235453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082F02LogDown = ((q11EdgeS003G026082F02LogDown - (1 : Rat)) / (q11EdgeS003G026082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082F02LogDown = N3.frac (-9069241283) (59650235453) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt23 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9069241283 : Int) * 59650235453 = (-9069241283 : Int) * 59650235453 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082F02LogDown = q11EdgeS003G026082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082F02LogH0 : Rat := ((1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572 : Rat) / 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785)
def q11EdgeS003G026082F02LogH1 : Rat := ((187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683 : Rat) / 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865)
def q11EdgeS003G026082F02LogH2 : Rat := ((31742985221199078073840459317414560969798503351860664953827082489952 : Rat) / 156090406832791426269396689954400078109121153139725017709504177549985)
def q11EdgeS003G026082F02LogH3 : Rat := ((1276344305790368113313163504795623145604482719 : Rat) / 8773681883453487800735245637005503980079780933)
def q11EdgeS003G026082F02LogH4 : Rat := ((39879916722625162642100 : Rat) / 352256908370235473405691)
def q11EdgeS003G026082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F02LogP1 : Rat := ((82251137449271486089 : Rat) / 3558150589598338115209)
def q11EdgeS003G026082F02LogP2 : Rat := ((6765249611698950306844734598618520515921 : Rat) / 12660435618259001155462114916313858557113681)
def q11EdgeS003G026082F02LogP3 : Rat := ((556449475690480911255495907637108403398466490763362654522969 : Rat) / 45047736459680065301413186134025996568288933085057725168688074329)
def q11EdgeS003G026082F02LogP4 : Rat := ((45768602308592797904467874292842722764560109839305714606777124698131180014478241 : Rat) / 160286630044081176831498511470748838906341854028457634188214556989405073758249557369761)
def q11EdgeS003G026082F02LogP5 : Rat := ((3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449 : Rat) / 570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049)
def q11EdgeS003G026082F02LogP6 : Rat := ((309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961 : Rat) / 2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241)
theorem q11EdgeS003G026082F02LogH6_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 6 0 = q11EdgeS003G026082F02LogH6 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082F02LogH5_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 5 1 = q11EdgeS003G026082F02LogH5 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3558150589598338115209 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH6)) = q11EdgeS003G026082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 5 0 q11EdgeS003G026082F02LogH6 q11EdgeS003G026082F02LogH5 q11EdgeS003G026082F02LogH6_exact hBridge32
theorem q11EdgeS003G026082F02LogH4_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 4 2 = q11EdgeS003G026082F02LogH4 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH4 = N3.frac (39879916722625162642100) (352256908370235473405691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39139656485581719267299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (1 : Int) * (39139656485581719267299 : Int) = (82251137449271486089 : Int) * 3558150589598338115209 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH5) = N3.frac (82251137449271486089) (39139656485581719267299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39139656485581719267299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352256908370235473405691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39139656485581719267299 + (82251137449271486089 : Int) * 9) * (352256908370235473405691 : Int) = (39879916722625162642100 : Int) * 9 * 39139656485581719267299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH5)) = N3.frac (39879916722625162642100) (352256908370235473405691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352256908370235473405691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352256908370235473405691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39879916722625162642100 : Int) * 352256908370235473405691 = (39879916722625162642100 : Int) * 352256908370235473405691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH5)) = q11EdgeS003G026082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 4 1 q11EdgeS003G026082F02LogH5 q11EdgeS003G026082F02LogH4 q11EdgeS003G026082F02LogH5_exact hBridge32
theorem q11EdgeS003G026082F02LogH3_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 3 3 = q11EdgeS003G026082F02LogH3 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH3 = N3.frac (1276344305790368113313163504795623145604482719) (8773681883453487800735245637005503980079780933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH4 = N3.frac (39879916722625162642100) (352256908370235473405691) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352256908370235473405691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1253383126207641114390749376715071997154254419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (39879916722625162642100 : Int) * (1253383126207641114390749376715071997154254419 : Int) = (3280168511818142703202018297221592635746900 : Int) * 3558150589598338115209 * 352256908370235473405691 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH4) = N3.frac (3280168511818142703202018297221592635746900) (1253383126207641114390749376715071997154254419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1253383126207641114390749376715071997154254419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8773681883453487800735245637005503980079780933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1253383126207641114390749376715071997154254419 + (3280168511818142703202018297221592635746900 : Int) * 7) * (8773681883453487800735245637005503980079780933 : Int) = (1276344305790368113313163504795623145604482719 : Int) * 7 * 1253383126207641114390749376715071997154254419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH4)) = N3.frac (1276344305790368113313163504795623145604482719) (8773681883453487800735245637005503980079780933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8773681883453487800735245637005503980079780933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8773681883453487800735245637005503980079780933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1276344305790368113313163504795623145604482719 : Int) * 8773681883453487800735245637005503980079780933 = (1276344305790368113313163504795623145604482719 : Int) * 8773681883453487800735245637005503980079780933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH4)) = q11EdgeS003G026082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 3 2 q11EdgeS003G026082F02LogH4 q11EdgeS003G026082F02LogH3 q11EdgeS003G026082F02LogH4_exact hBridge32
theorem q11EdgeS003G026082F02LogH2_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 2 4 = q11EdgeS003G026082F02LogH2 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH2 = N3.frac (31742985221199078073840459317414560969798503351860664953827082489952) (156090406832791426269396689954400078109121153139725017709504177549985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH3 = N3.frac (1276344305790368113313163504795623145604482719) (8773681883453487800735245637005503980079780933) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8773681883453487800735245637005503980079780933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31218081366558285253879337990880015621824230627945003541900835509997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (1276344305790368113313163504795623145604482719 : Int) * (31218081366558285253879337990880015621824230627945003541900835509997 : Int) = (104980770928158563992224265306909069594854544783132282385249395991 : Int) * 3558150589598338115209 * 8773681883453487800735245637005503980079780933 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH3) = N3.frac (104980770928158563992224265306909069594854544783132282385249395991) (31218081366558285253879337990880015621824230627945003541900835509997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31218081366558285253879337990880015621824230627945003541900835509997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (156090406832791426269396689954400078109121153139725017709504177549985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31218081366558285253879337990880015621824230627945003541900835509997 + (104980770928158563992224265306909069594854544783132282385249395991 : Int) * 5) * (156090406832791426269396689954400078109121153139725017709504177549985 : Int) = (31742985221199078073840459317414560969798503351860664953827082489952 : Int) * 5 * 31218081366558285253879337990880015621824230627945003541900835509997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH3)) = N3.frac (31742985221199078073840459317414560969798503351860664953827082489952) (156090406832791426269396689954400078109121153139725017709504177549985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (156090406832791426269396689954400078109121153139725017709504177549985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (156090406832791426269396689954400078109121153139725017709504177549985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31742985221199078073840459317414560969798503351860664953827082489952 : Int) * 156090406832791426269396689954400078109121153139725017709504177549985 = (31742985221199078073840459317414560969798503351860664953827082489952 : Int) * 156090406832791426269396689954400078109121153139725017709504177549985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH3)) = q11EdgeS003G026082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 2 3 q11EdgeS003G026082F02LogH3 q11EdgeS003G026082F02LogH2 q11EdgeS003G026082F02LogH3_exact hBridge32
theorem q11EdgeS003G026082F02LogH1_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 1 5 = q11EdgeS003G026082F02LogH1 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH1 = N3.frac (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683) (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH2 = N3.frac (31742985221199078073840459317414560969798503351860664953827082489952) (156090406832791426269396689954400078109121153139725017709504177549985) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156090406832791426269396689954400078109121153139725017709504177549985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (31742985221199078073840459317414560969798503351860664953827082489952 : Int) * (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) = (2610896640479038818154421928210630373150935925777721405806818643260956993619925450277728 : Int) * 3558150589598338115209 * 156090406832791426269396689954400078109121153139725017709504177549985 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH2) = N3.frac (2610896640479038818154421928210630373150935925777721405806818643260956993619925450277728) (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 + (2610896640479038818154421928210630373150935925777721405806818643260956993619925450277728 : Int) * 3) * (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) = (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683 : Int) * 3 * 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH2)) = N3.frac (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683) (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683 : Int) * 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 = (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683 : Int) * 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH2)) = q11EdgeS003G026082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 1 4 q11EdgeS003G026082F02LogH2 q11EdgeS003G026082F02LogH1 q11EdgeS003G026082F02LogH2_exact hBridge32
theorem q11EdgeS003G026082F02LogH0_exact : hsum (q11EdgeS003G026082F02LogY ^ 2) 0 6 = q11EdgeS003G026082F02LogH0 := by
  have hBridge1 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt2 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge6 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge8 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F02LogH0 = N3.frac (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572) (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F02LogH1 = N3.frac (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683) (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865) := rfl
  have hInt19 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (82251137449271486089 : Int) * (187741954341392798058535202676925539309975777328646288893194631966023817184398164212351683 : Int) * (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) = (15441989291528750632136640604542553789766851123130585035329602803182371634589831769981654351380267790910237787 : Int) * 3558150589598338115209 * 555393173102741277721142342246144726810474524208605702462163439968288580572334716286221865 := rfl
  have hBridge23 : ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH1) = N3.frac (15441989291528750632136640604542553789766851123130585035329602803182371634589831769981654351380267790910237787) (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 + (15441989291528750632136640604542553789766851123130585035329602803182371634589831769981654351380267790910237787 : Int) * 1) * (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) = (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572 : Int) * 1 * 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH1)) = N3.frac (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572) (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572 : Int) * 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 = (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572 : Int) * 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F02LogY ^ 2) * q11EdgeS003G026082F02LogH1)) = q11EdgeS003G026082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 0 5 q11EdgeS003G026082F02LogH1 q11EdgeS003G026082F02LogH0 q11EdgeS003G026082F02LogH1_exact hBridge32
theorem q11EdgeS003G026082F02LogP0_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F02LogP0 := by
  have hBridge1 : q11EdgeS003G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082F02LogP1_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F02LogP1 := by
  have hBridge1 : q11EdgeS003G026082F02LogP1 = N3.frac (82251137449271486089) (3558150589598338115209) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (82251137449271486089 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 1 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP0 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82251137449271486089 : Int) * 3558150589598338115209 = (82251137449271486089 : Int) * 3558150589598338115209 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP0 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 0 q11EdgeS003G026082F02LogP0 q11EdgeS003G026082F02LogP1 q11EdgeS003G026082F02LogP0_exact hBridge19
theorem q11EdgeS003G026082F02LogP2_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F02LogP2 := by
  have hBridge1 : q11EdgeS003G026082F02LogP2 = N3.frac (6765249611698950306844734598618520515921) (12660435618259001155462114916313858557113681) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP1 = N3.frac (82251137449271486089) (3558150589598338115209) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12660435618259001155462114916313858557113681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (82251137449271486089 : Int) * (82251137449271486089 : Int) * (12660435618259001155462114916313858557113681 : Int) = (6765249611698950306844734598618520515921 : Int) * 3558150589598338115209 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP1 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (6765249611698950306844734598618520515921) (12660435618259001155462114916313858557113681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12660435618259001155462114916313858557113681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12660435618259001155462114916313858557113681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6765249611698950306844734598618520515921 : Int) * 12660435618259001155462114916313858557113681 = (6765249611698950306844734598618520515921 : Int) * 12660435618259001155462114916313858557113681 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP1 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 1 q11EdgeS003G026082F02LogP1 q11EdgeS003G026082F02LogP2 q11EdgeS003G026082F02LogP1_exact hBridge19
theorem q11EdgeS003G026082F02LogP3_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F02LogP3 := by
  have hBridge1 : q11EdgeS003G026082F02LogP3 = N3.frac (556449475690480911255495907637108403398466490763362654522969) (45047736459680065301413186134025996568288933085057725168688074329) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP2 = N3.frac (6765249611698950306844734598618520515921) (12660435618259001155462114916313858557113681) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (12660435618259001155462114916313858557113681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45047736459680065301413186134025996568288933085057725168688074329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6765249611698950306844734598618520515921 : Int) * (82251137449271486089 : Int) * (45047736459680065301413186134025996568288933085057725168688074329 : Int) = (556449475690480911255495907637108403398466490763362654522969 : Int) * 12660435618259001155462114916313858557113681 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP2 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (556449475690480911255495907637108403398466490763362654522969) (45047736459680065301413186134025996568288933085057725168688074329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45047736459680065301413186134025996568288933085057725168688074329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45047736459680065301413186134025996568288933085057725168688074329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556449475690480911255495907637108403398466490763362654522969 : Int) * 45047736459680065301413186134025996568288933085057725168688074329 = (556449475690480911255495907637108403398466490763362654522969 : Int) * 45047736459680065301413186134025996568288933085057725168688074329 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP2 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 2 q11EdgeS003G026082F02LogP2 q11EdgeS003G026082F02LogP3 q11EdgeS003G026082F02LogP2_exact hBridge19
theorem q11EdgeS003G026082F02LogP4_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F02LogP4 := by
  have hBridge1 : q11EdgeS003G026082F02LogP4 = N3.frac (45768602308592797904467874292842722764560109839305714606777124698131180014478241) (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP3 = N3.frac (556449475690480911255495907637108403398466490763362654522969) (45047736459680065301413186134025996568288933085057725168688074329) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (45047736459680065301413186134025996568288933085057725168688074329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556449475690480911255495907637108403398466490763362654522969 : Int) * (82251137449271486089 : Int) * (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 : Int) = (45768602308592797904467874292842722764560109839305714606777124698131180014478241 : Int) * 45047736459680065301413186134025996568288933085057725168688074329 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP3 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (45768602308592797904467874292842722764560109839305714606777124698131180014478241) (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45768602308592797904467874292842722764560109839305714606777124698131180014478241 : Int) * 160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 = (45768602308592797904467874292842722764560109839305714606777124698131180014478241 : Int) * 160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP3 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 3 q11EdgeS003G026082F02LogP3 q11EdgeS003G026082F02LogP4 q11EdgeS003G026082F02LogP3_exact hBridge19
theorem q11EdgeS003G026082F02LogP5_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F02LogP5 := by
  have hBridge1 : q11EdgeS003G026082F02LogP5 = N3.frac (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449) (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP4 = N3.frac (45768602308592797904467874292842722764560109839305714606777124698131180014478241) (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45768602308592797904467874292842722764560109839305714606777124698131180014478241 : Int) * (82251137449271486089 : Int) * (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 : Int) = (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449 : Int) * 160286630044081176831498511470748838906341854028457634188214556989405073758249557369761 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP4 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449) (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449 : Int) * 570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 = (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449 : Int) * 570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP4 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 4 q11EdgeS003G026082F02LogP4 q11EdgeS003G026082F02LogP5 q11EdgeS003G026082F02LogP4_exact hBridge19
theorem q11EdgeS003G026082F02LogP6_exact : (q11EdgeS003G026082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F02LogP6 := by
  have hBridge1 : q11EdgeS003G026082F02LogP6 = N3.frac (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961) (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241) := rfl
  have hBridge2 : q11EdgeS003G026082F02LogP5 = N3.frac (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449) (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049) := rfl
  have hBridge3 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hInt4 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge8 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge10 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge9.trans hBridge8
  have hInt11 : (570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3764519599345110473051622529462111845865142371910733326878875797388944415282372550181832870024689449 : Int) * (82251137449271486089 : Int) * (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 : Int) = (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961 : Int) * 570323967196078135420587386273821695362163310553754307664760107499709228742441655378937059210910312230795049 * 3558150589598338115209 := rfl
  have hBridge15 : (q11EdgeS003G026082F02LogP5 * (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961) (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961 : Int) * 2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 = (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961 : Int) * 2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 := rfl
  have hBridge19 : (q11EdgeS003G026082F02LogP5 * (q11EdgeS003G026082F02LogY ^ 2)) = q11EdgeS003G026082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02LogY ^ 2) 5 q11EdgeS003G026082F02LogP5 q11EdgeS003G026082F02LogP6 q11EdgeS003G026082F02LogP5_exact hBridge19
def q11EdgeS003G026082F02LogPositive : QI := ⟨((3473664145411 : Rat) / 1099511627776), ((1736832072759 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F02LogPositive_exact : logPos q11EdgeS003G026082F02LogArgument q11EdgeS003G026082F02LogK = q11EdgeS003G026082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082F02LogArgument q11EdgeS003G026082F02LogK q11EdgeS003G026082F02LogDown q11EdgeS003G026082F02LogUp q11EdgeS003G026082F02LogY q11EdgeS003G026082F02LogH0 q11EdgeS003G026082F02LogP6 q11EdgeS003G026082F02LogPositive
    q11EdgeS003G026082F02LogDown_exact q11EdgeS003G026082F02LogUp_exact q11EdgeS003G026082F02LogY_exact q11EdgeS003G026082F02LogH0_exact q11EdgeS003G026082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02LogDown = N3.frac (25290497085) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G026082F02LogUp = N3.frac (809295906721) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082F02LogY = N3.frac (-9069241283) (59650235453) := rfl
  have hBridge7 : q11EdgeS003G026082F02LogH0 = N3.frac (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572) (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785) := rfl
  have hBridge8 : q11EdgeS003G026082F02LogP6 = N3.frac (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961) (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (25290497085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25290497084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (59650235453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59650235452 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9069241283 : Int) * 1 < (0 : Int) * 59650235453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9069241282 rfl
  have hBridge16 : q11EdgeS003G026082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082F02LogY) = N3.frac (9069241283) (59650235453) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9069241283) (59650235453))
  have hInt18 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9069241283 : Int) * (1991614535625939489864471934043334728219662722191889261093723375289674849227150167657998564517184499670615082572 : Int) * (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) = (-18062432766321644667138828939220664428157350252438842334475561767359221226257670944964292006473988627340442208864436219876 : Int) * 59650235453 * 1976172546334410739232335293438792174429895871068758676058393772486492477592560335888016910165804231879704844785 := rfl
  have hBridge22 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0) = N3.frac (-18062432766321644667138828939220664428157350252438842334475561767359221226257670944964292006473988627340442208864436219876) (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18062432766321644667138828939220664428157350252438842334475561767359221226257670944964292006473988627340442208864436219876 : Int) * (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) = (-36124865532643289334277657878441328856314700504877684668951123534718442452515341889928584012947977254680884417728872439752 : Int) * 1 * 117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) = N3.frac (-36124865532643289334277657878441328856314700504877684668951123534718442452515341889928584012947977254680884417728872439752) (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121048136916831924614487967502832959811392708520012838020812566236052882918111883901727802094995025997619952580205830472738302382425353144173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9069241283 : Int) * (309636018996211106608048466146854938367692883568698101951477687833673846981361241702973988489436705937973723872948574961 : Int) * (121048136916831924614487967502832959811392708520012838020812566236052882918111883901727802094995025997619952580205830472738302382425353144173 : Int) = (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 59650235453 * 2029298560140788663627405707280418499832618062541360577868238481570790974529162750825995504809311519376274616566949470826228800241 := rfl
  have hBridge32 : ((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) = N3.frac (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963) (121048136916831924614487967502832959811392708520012838020812566236052882918111883901727802094995025997619952580205830472738302382425353144173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (59650235453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9069241283 : Int) * (-9069241283 : Int) * (3558150589598338115209 : Int) = (82251137449271486089 : Int) * 59650235453 * 59650235453 := rfl
  have hBridge37 : (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) = N3.frac (82251137449271486089) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082F02LogY ^ 2) = (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogY) := pow_two q11EdgeS003G026082F02LogY
  have hBridge39 : (q11EdgeS003G026082F02LogY ^ 2) = N3.frac (82251137449271486089) (3558150589598338115209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3558150589598338115209 - (82251137449271486089 : Int) * 1) * (3558150589598338115209 : Int) = (3475899452149066629120 : Int) * 1 * 3558150589598338115209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2)) = N3.frac (3475899452149066629120) (3558150589598338115209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (121048136916831924614487967502832959811392708520012838020812566236052882918111883901727802094995025997619952580205830472738302382425353144173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3558150589598338115209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (118249956599048213560595830777079330069979843699943234468058578716210621384627844795643448856423861336128314546319056739157886562613214576640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3475899452149066629120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 3558150589598338115209 * (118249956599048213560595830777079330069979843699943234468058578716210621384627844795643448856423861336128314546319056739157886562613214576640 : Int) = (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 121048136916831924614487967502832959811392708520012838020812566236052882918111883901727802094995025997619952580205830472738302382425353144173 * (3475899452149066629120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))) = N3.frac (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963) (118249956599048213560595830777079330069979843699943234468058578716210621384627844795643448856423861336128314546319056739157886562613214576640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (118249956599048213560595830777079330069979843699943234468058578716210621384627844795643448856423861336128314546319056739157886562613214576640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * (59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 : Int) = (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 1 * 118249956599048213560595830777079330069979843699943234468058578716210621384627844795643448856423861336128314546319056739157886562613214576640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2)))) = N3.frac (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963) (59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G026082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G026082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((809295906721 : Int) * 34359738368 - (25290497085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (809295906720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (25290497085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (809295906720 : Int) = (1 : Int) * 1099511627776 * (25290497085 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) / q11EdgeS003G026082F02LogDown) = N3.frac (1) (809295906720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-36124865532643289334277657878441328856314700504877684668951123534718442452515341889928584012947977254680884417728872439752 : Int) * 59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 - (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605) * (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) = (-597935239682543258764353045339013379776876357800064867450321315174299183191313163415962029821637508942684483968050864473396793747592798292723 : Int) * 117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 * 59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) = N3.frac (-597935239682543258764353045339013379776876357800064867450321315174299183191313163415962029821637508942684483968050864473396793747592798292723) (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-597935239682543258764353045339013379776876357800064867450321315174299183191313163415962029821637508942684483968050864473396793747592798292723 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560) * (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Int) = (117571759067529022948414070299438995870190614331555546150170079064362271683094043896354535325554609110072067436184489342205116298003205516624395572114948377 : Int) * 1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogK : Rat) * L2.lo)) = N3.frac (117571759067529022948414070299438995870190614331555546150170079064362271683094043896354535325554609110072067436184489342205116298003205516624395572114948377) (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-36124865532643289334277657878441328856314700504877684668951123534718442452515341889928584012947977254680884417728872439752 : Int) * 59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 + (2808163766184209988632827249243884747656700933126549192782084309354541690600786304788752920283566182908202533917787862972321314963 : Int) * 117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605) * (390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912 : Int) = (-119587047899440890039239037217849356265355992890944521172793813690136323754782682367262026741115963240793823179221899446964558958283918301033 : Int) * 117879157684602152671220584724665799248677134751523985779319742505808189550509550636828974532635771700728202763570069162605 * 59124978299524106780297915388539665034989921849971617234029289358105310692313922397821724428211930668064157273159528369578943281306607288320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) = N3.frac (-119587047899440890039239037217849356265355992890944521172793813690136323754782682367262026741115963240793823179221899446964558958283918301033) (390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (809295906720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-119587047899440890039239037217849356265355992890944521172793813690136323754782682367262026741115963240793823179221899446964558958283918301033 : Int) * 809295906720 + (1 : Int) * 390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912) * (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) = (-597935239494793559114598075001179679175377884586614178887679636997911393215867758197412955324052023733669651495469735662182841137810798261517 : Int) * 390224856776859104749966241564361789230933484209812673744593309763495050569271887825623381226198742409223438002852887239221025656623608102912 * 809295906720 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) / q11EdgeS003G026082F02LogDown)) = N3.frac (-597935239494793559114598075001179679175377884586614178887679636997911393215867758197412955324052023733669651495469735662182841137810798261517) (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-597935239494793559114598075001179679175377884586614178887679636997911393215867758197412955324052023733669651495469735662182841137810798261517 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560) * (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Int) = (117571759071110064277979320538949630830751367758156188035801926737428088692429757053295690773739905786796604656247433704300844954006267234843895649198833383 : Int) * 1951124283884295523749831207821808946154667421049063368722966548817475252846359439128116906130993712046117190014264436196105128283118040514560 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) / q11EdgeS003G026082F02LogDown)) + ((q11EdgeS003G026082F02LogK : Rat) * L2.hi)) = N3.frac (117571759071110064277979320538949630830751367758156188035801926737428088692429757053295690773739905786796604656247433704300844954006267234843895649198833383) (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3473664145411 : Int) * 37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 ≤ (117571759067529022948414070299438995870190614331555546150170079064362271683094043896354535325554609110072067436184489342205116298003205516624395572114948377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16641380559950045961171910978865191246297246304773620421136569590324662945816129044690296188901802817725397515734265636765309305511961088233684977479319552 rfl
  have hInt115 : (117571759067529022948414070299438995870190614331555546150170079064362271683094043896354535325554609110072067436184489342205116298003205516624395572114948377 : Int) * 1099511627776 < ((3473664145411 : Int)+1) * 37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20573361793189745980467630796300537249389617042262042587037688619237166675429435208699384790464379739306561827494349860749513240171290111766315022520680447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogK : Rat) * L2.lo))) = N3.frac (3473664145411) 1099511627776 := root129_rdn_cert (3473664145411 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3473664145518 : Int)-1) * 37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 < (117571759071110064277979320538949630830751367758156188035801926737428088692429757053295690773739905786796604656247433704300844954006267234843895649198833383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9275272530551665396492597960785532526131229476512202833739531694828884731975898065850486670965622564043587880697592198929263302401300107693563222538846207 rfl
  have hInt119 : (117571759071110064277979320538949630830751367758156188035801926737428088692429757053295690773739905786796604656247433704300844954006267234843895649198833383 : Int) * 1099511627776 ≤ (3473664145518 : Int) * 37214742353139791941639541775165728495686863347035663008174258209561829621245564253389680979366182557031959343228615497514822545683251200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27939469822588126545146943814380195969555633870523460174434726514732944889269666187539194308400559992988371462531023298585559243281951092306436777461153792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) / q11EdgeS003G026082F02LogDown)) + ((q11EdgeS003G026082F02LogK : Rat) * L2.hi))) = N3.frac (3473664145518) 1099511627776 := root129_rup_cert (3473664145518 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082F02LogPositive.lo = N3.frac (3473664145411) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G026082F02LogPositive.hi = N3.frac (1736832072759) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3473664145411 : Int) * 1099511627776 = (3473664145411 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogK : Rat) * L2.lo))) = q11EdgeS003G026082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3473664145518 : Int) * 549755813888 = (1736832072759 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082F02LogY * q11EdgeS003G026082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F02LogY) * q11EdgeS003G026082F02LogP6) / ((1 : Rat) - (q11EdgeS003G026082F02LogY ^ 2))))) + ((q11EdgeS003G026082F02LogUp - q11EdgeS003G026082F02LogDown) / q11EdgeS003G026082F02LogDown)) + ((q11EdgeS003G026082F02LogK : Rat) * L2.hi))) = q11EdgeS003G026082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082F02LogValue : QI := ⟨((3473664145411 : Rat) / 1099511627776), ((1736832072759 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F02LogValue_exact : logI q11EdgeS003G026082F02LogArgument = q11EdgeS003G026082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082F02LogArgument q11EdgeS003G026082F02LogK q11EdgeS003G026082F02LogPositive q11EdgeS003G026082F02LogValue q11EdgeS003G026082F02LogK_exact q11EdgeS003G026082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02LogArgument = N3.frac (2425629270875216655540832185445296805559081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (2425629270875216655540832185445296805559081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2425629270875216655540832185445296805559080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F02LogPositive.lo = N3.frac (3473664145411) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G026082F02LogPositive.hi = N3.frac (1736832072759) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082F02LogValue.lo = N3.frac (3473664145411) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G026082F02LogValue.hi = N3.frac (1736832072759) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3473664145411 : Int) * 1099511627776 = (3473664145411 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G026082F02LogPositive.lo = q11EdgeS003G026082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1736832072759 : Int) * 549755813888 = (1736832072759 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082F02LogPositive.hi = q11EdgeS003G026082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082F02AtanMagnitude : Rat := ((1553012189694080850509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082F02AtanReduced : Rat := ((117398507387500000000 : Rat) / 1553012189694080850509)
def q11EdgeS003G026082F02AtanRatio : Rat := ((117398507387500000000 : Rat) / 1553012189694080850509)
def q11EdgeS003G026082F02AtanDown : Rat := ((83116555563 : Rat) / 1099511627776)
def q11EdgeS003G026082F02AtanUp : Rat := ((20779138891 : Rat) / 274877906944)
def q11EdgeS003G026082F02AtanIndex : Nat := 0
theorem q11EdgeS003G026082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082F02AtanArgument = q11EdgeS003G026082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082F02AtanArgument = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (1553012189694080850509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553012189694080850509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082F02AtanMagnitude = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1553012189694080850509 : Int) * 117398507387500000000 = (1553012189694080850509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082F02AtanArgument = q11EdgeS003G026082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082F02AtanMagnitude = q11EdgeS003G026082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G026082F02AtanMagnitude = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (1553012189694080850509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435613682306580850508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (1553012189694080850509 : Int) = (117398507387500000000 : Int) * 1 * (1553012189694080850509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082F02AtanMagnitude) = N3.frac (117398507387500000000) (1553012189694080850509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082F02AtanReduced = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hInt14 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 1553012189694080850509 = (117398507387500000000 : Int) * 1553012189694080850509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082F02AtanMagnitude) = q11EdgeS003G026082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082F02AtanIndex_exact : atIdx q11EdgeS003G026082F02AtanReduced = q11EdgeS003G026082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G026082F02AtanReduced = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1553012189694080850509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1553012189694080850508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (117398507387500000000 : Int) * 8 < (1 : Int) * 1553012189694080850509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613824130594080850508 rfl
  have hBridge13 : q11EdgeS003G026082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G026082F02AtanIndex]
theorem q11EdgeS003G026082F02AtanRatio_exact : (q11EdgeS003G026082F02AtanReduced - (q11EdgeS003G026082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082F02AtanReduced * ((q11EdgeS003G026082F02AtanIndex : Rat) / 4)) = q11EdgeS003G026082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G026082F02AtanReduced = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G026082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G026082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G026082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 1 - (0 : Int) * 1553012189694080850509) * (1553012189694080850509 : Int) = (117398507387500000000 : Int) * 1553012189694080850509 * 1 := rfl
  have hBridge16 : (q11EdgeS003G026082F02AtanReduced - ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (117398507387500000000) (1553012189694080850509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1553012189694080850509 * 1 := rfl
  have hBridge22 : (q11EdgeS003G026082F02AtanReduced * ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082F02AtanReduced * ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117398507387500000000 : Int) * 1 * (1553012189694080850509 : Int) = (117398507387500000000 : Int) * 1553012189694080850509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F02AtanReduced - ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F02AtanReduced * ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117398507387500000000) (1553012189694080850509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082F02AtanRatio = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hInt35 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1553012189694080850509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117398507387500000000 : Int) * 1553012189694080850509 = (117398507387500000000 : Int) * 1553012189694080850509 := rfl
  have hBridge38 : ((q11EdgeS003G026082F02AtanReduced - ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F02AtanReduced * ((q11EdgeS003G026082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082F02AtanDown_exact : rdn q11EdgeS003G026082F02AtanRatio = q11EdgeS003G026082F02AtanDown := by
  have hBridge1 : q11EdgeS003G026082F02AtanRatio = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hInt2 : 0 < (1553012189694080850509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83116555563 : Int) * 1553012189694080850509 ≤ (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1378519211654404668433 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 < ((83116555563 : Int)+1) * 1553012189694080850509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174492978039676182075 rfl
  have hBridge5 : (rdn q11EdgeS003G026082F02AtanRatio) = N3.frac (83116555563) 1099511627776 := root129_rdn_cert (83116555563 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83116555563 : Int) * 1099511627776 = (83116555563 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082F02AtanRatio) = q11EdgeS003G026082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082F02AtanUp_exact : rup q11EdgeS003G026082F02AtanRatio = q11EdgeS003G026082F02AtanUp := by
  have hBridge1 : q11EdgeS003G026082F02AtanRatio = N3.frac (117398507387500000000) (1553012189694080850509) := rfl
  have hInt2 : 0 < (1553012189694080850509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83116555564 : Int)-1) * 1553012189694080850509 < (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378519211654404668432 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 ≤ (83116555564 : Int) * 1553012189694080850509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 174492978039676182076 rfl
  have hBridge5 : (rup q11EdgeS003G026082F02AtanRatio) = N3.frac (83116555564) 1099511627776 := root129_rup_cert (83116555564 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F02AtanUp = N3.frac (20779138891) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83116555564 : Int) * 274877906944 = (20779138891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082F02AtanRatio) = q11EdgeS003G026082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082F02AtanH0 : Rat := ((992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G026082F02AtanH1 : Rat := ((819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G026082F02AtanH2 : Rat := ((135494368563016141444717487397769708774930947008304095503633989923458587557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082F02AtanH3 : Rat := ((16005398681540881206351703587346266461721484259031 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082F02AtanH4 : Rat := ((13236008759483005525545215 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F02AtanP1 : Rat := ((6908361808657266246969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082F02AtanP2 : Rat := ((47725462879314294940928269639308714501686961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082F02AtanP3 : Rat := ((329704765055944924269901705263742526123893659040085181875753071209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082F02AtanP4 : Rat := ((2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082F02AtanP5 : Rat := ((15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082F02AtanP6 : Rat := ((108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082F02AtanH6_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 6 0 = q11EdgeS003G026082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082F02AtanH5_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 5 1 = q11EdgeS003G026082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6908361808657266246969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH6)) = q11EdgeS003G026082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 5 0 q11EdgeS003G026082F02AtanH6 q11EdgeS003G026082F02AtanH5 q11EdgeS003G026082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4154e6c906e7e2e8 : q11EdgeS003G026082F02AtanH4 = N3.frac (13236008759483005525545215) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanH4_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 4 2 = q11EdgeS003G026082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH4 = N3.frac (13236008759483005525545215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4154e6c906e7e2e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6908361808657266246969 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6908361808657266246969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH5) = N3.frac (-6908361808657266246969) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6908361808657266246969 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236008759483005525545215 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH5)) = N3.frac (13236008759483005525545215) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236008759483005525545215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236008759483005525545215 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH5)) = q11EdgeS003G026082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 4 1 q11EdgeS003G026082F02AtanH5 q11EdgeS003G026082F02AtanH4 q11EdgeS003G026082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_237cc1dc7601962e : q11EdgeS003G026082F02AtanH3 = N3.frac (16005398681540881206351703587346266461721484259031) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanH3_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 3 3 = q11EdgeS003G026082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH3 = N3.frac (16005398681540881206351703587346266461721484259031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_237cc1dc7601962e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH4 = N3.frac (13236008759483005525545215) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4154e6c906e7e2e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6908361808657266246969 : Int) * (13236008759483005525545215 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-10159904157007270555547081790406679213396244815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH4) = N3.frac (-10159904157007270555547081790406679213396244815) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-10159904157007270555547081790406679213396244815 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16005398681540881206351703587346266461721484259031 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH4)) = N3.frac (16005398681540881206351703587346266461721484259031) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16005398681540881206351703587346266461721484259031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16005398681540881206351703587346266461721484259031 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH4)) = q11EdgeS003G026082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 3 2 q11EdgeS003G026082F02AtanH4 q11EdgeS003G026082F02AtanH3 q11EdgeS003G026082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bd3d200e969e06f : q11EdgeS003G026082F02AtanH2 = N3.frac (135494368563016141444717487397769708774930947008304095503633989923458587557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanH2_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 2 4 = q11EdgeS003G026082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH2 = N3.frac (135494368563016141444717487397769708774930947008304095503633989923458587557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bd3d200e969e06f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH3 = N3.frac (16005398681540881206351703587346266461721484259031) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_237cc1dc7601962e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6908361808657266246969 : Int) * (16005398681540881206351703587346266461721484259031 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-110571084983890386639284031887003388757062610223712854345937515214627039 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH3) = N3.frac (-110571084983890386639284031887003388757062610223712854345937515214627039) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-110571084983890386639284031887003388757062610223712854345937515214627039 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135494368563016141444717487397769708774930947008304095503633989923458587557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH3)) = N3.frac (135494368563016141444717487397769708774930947008304095503633989923458587557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135494368563016141444717487397769708774930947008304095503633989923458587557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135494368563016141444717487397769708774930947008304095503633989923458587557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH3)) = q11EdgeS003G026082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 2 3 q11EdgeS003G026082F02AtanH3 q11EdgeS003G026082F02AtanH2 q11EdgeS003G026082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_022c13029925640d : q11EdgeS003G026082F02AtanH1 = N3.frac (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanH1_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 1 5 = q11EdgeS003G026082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH1 = N3.frac (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_022c13029925640d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH2 = N3.frac (135494368563016141444717487397769708774930947008304095503633989923458587557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5bd3d200e969e06f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6908361808657266246969 : Int) * (135494368563016141444717487397769708774930947008304095503633989923458587557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-936044121068872427955060310150810681012431072696890842479570632527023810006417612471883072364733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH2) = N3.frac (-936044121068872427955060310150810681012431072696890842479570632527023810006417612471883072364733) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-936044121068872427955060310150810681012431072696890842479570632527023810006417612471883072364733 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH2)) = N3.frac (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH2)) = q11EdgeS003G026082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 1 4 q11EdgeS003G026082F02AtanH2 q11EdgeS003G026082F02AtanH1 q11EdgeS003G026082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e643310a5ed1d519 : q11EdgeS003G026082F02AtanH0 = N3.frac (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanH0_exact : hsum (-q11EdgeS003G026082F02AtanDown ^ 2) 0 6 = q11EdgeS003G026082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge8 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (-6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F02AtanH0 = N3.frac (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e643310a5ed1d519
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F02AtanH1 = N3.frac (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_022c13029925640d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6908361808657266246969 : Int) * (819546876466343764438218175944825132079003947889220643902172307113973522995527358921424754253487561 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1887242113928147919784711818987452441622000880819223588150605918896453258956225466129328043667274828403331058832598484203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH1) = N3.frac (-1887242113928147919784711818987452441622000880819223588150605918896453258956225466129328043667274828403331058832598484203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1887242113928147919784711818987452441622000880819223588150605918896453258956225466129328043667274828403331058832598484203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH1)) = N3.frac (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F02AtanDown ^ 2)) * q11EdgeS003G026082F02AtanH1)) = q11EdgeS003G026082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F02AtanDown ^ 2) 0 5 q11EdgeS003G026082F02AtanH1 q11EdgeS003G026082F02AtanH0 q11EdgeS003G026082F02AtanH1_exact hBridge33
theorem q11EdgeS003G026082F02AtanP0_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf3aff3c87d21290 : q11EdgeS003G026082F02AtanP1 = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP1_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP1 = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf3aff3c87d21290
  have hBridge2 : q11EdgeS003G026082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP0 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6908361808657266246969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6908361808657266246969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP0 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 0 q11EdgeS003G026082F02AtanP0 q11EdgeS003G026082F02AtanP1 q11EdgeS003G026082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58135688ca544143 : q11EdgeS003G026082F02AtanP2 = N3.frac (47725462879314294940928269639308714501686961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP2_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP2 = N3.frac (47725462879314294940928269639308714501686961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58135688ca544143
  have hBridge2 : q11EdgeS003G026082F02AtanP1 = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cf3aff3c87d21290
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6908361808657266246969 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47725462879314294940928269639308714501686961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP1 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (47725462879314294940928269639308714501686961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47725462879314294940928269639308714501686961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47725462879314294940928269639308714501686961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP1 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 1 q11EdgeS003G026082F02AtanP1 q11EdgeS003G026082F02AtanP2 q11EdgeS003G026082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1782919748cc7c1 : q11EdgeS003G026082F02AtanP3 = N3.frac (329704765055944924269901705263742526123893659040085181875753071209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP3_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP3 = N3.frac (329704765055944924269901705263742526123893659040085181875753071209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1782919748cc7c1
  have hBridge2 : q11EdgeS003G026082F02AtanP2 = N3.frac (47725462879314294940928269639308714501686961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58135688ca544143
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47725462879314294940928269639308714501686961 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (329704765055944924269901705263742526123893659040085181875753071209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP2 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (329704765055944924269901705263742526123893659040085181875753071209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (329704765055944924269901705263742526123893659040085181875753071209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (329704765055944924269901705263742526123893659040085181875753071209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP2 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 2 q11EdgeS003G026082F02AtanP2 q11EdgeS003G026082F02AtanP3 q11EdgeS003G026082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b3f60d866cdc66a : q11EdgeS003G026082F02AtanP4 = N3.frac (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP4_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP4 = N3.frac (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b3f60d866cdc66a
  have hBridge2 : q11EdgeS003G026082F02AtanP3 = N3.frac (329704765055944924269901705263742526123893659040085181875753071209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1782919748cc7c1
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (329704765055944924269901705263742526123893659040085181875753071209 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP3 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP3 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 3 q11EdgeS003G026082F02AtanP3 q11EdgeS003G026082F02AtanP4 q11EdgeS003G026082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_174399a347a3c136 : q11EdgeS003G026082F02AtanP5 = N3.frac (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP5_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP5 = N3.frac (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_174399a347a3c136
  have hBridge2 : q11EdgeS003G026082F02AtanP4 = N3.frac (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b3f60d866cdc66a
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2277719807044806711713758042254954650844982472822473435531720025000505986646114837415521 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP4 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP4 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 4 q11EdgeS003G026082F02AtanP4 q11EdgeS003G026082F02AtanP5 q11EdgeS003G026082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27525128b20a422e : q11EdgeS003G026082F02AtanP6 = N3.frac (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanP6_exact : (q11EdgeS003G026082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G026082F02AtanP6 = N3.frac (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27525128b20a422e
  have hBridge2 : q11EdgeS003G026082F02AtanP5 = N3.frac (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_174399a347a3c136
  have hBridge3 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83116555563 : Int) * (83116555563 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6908361808657266246969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F02AtanDown ^ 2) = (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanDown) := pow_two q11EdgeS003G026082F02AtanDown
  have hBridge10 : (q11EdgeS003G026082F02AtanDown ^ 2) = N3.frac (6908361808657266246969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15735312525810540381168687241497102587305306804882346860638496948833934132606723176552423033555053107259805849 : Int) * (6908361808657266246969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F02AtanP5 * (q11EdgeS003G026082F02AtanDown ^ 2)) = N3.frac (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F02AtanP5 * (q11EdgeS003G026082F02AtanDown ^ 2)) = q11EdgeS003G026082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F02AtanDown ^ 2) 5 q11EdgeS003G026082F02AtanP5 q11EdgeS003G026082F02AtanP6 q11EdgeS003G026082F02AtanP5_exact hBridge19
def q11EdgeS003G026082F02AtanSeries : QI := ⟨((1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Rat) / (5005 * 2 ^ 520)), ((1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082F02AtanShifted : QI := ⟨((1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Rat) / (5005 * 2 ^ 520)), ((1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082F02AtanPositive : QI := ⟨((489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G026082F02AtanValue : QI := ⟨((102759378259 : Rat) / 68719476736), ((822075026073 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5ba4be88a3402201 : q11EdgeS003G026082F02AtanSeries.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c5b56b538f15c83 : q11EdgeS003G026082F02AtanSeries.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanSeries_exact : atser q11EdgeS003G026082F02AtanRatio = q11EdgeS003G026082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082F02AtanRatio q11EdgeS003G026082F02AtanDown q11EdgeS003G026082F02AtanUp q11EdgeS003G026082F02AtanH0 q11EdgeS003G026082F02AtanP6 q11EdgeS003G026082F02AtanSeries
    q11EdgeS003G026082F02AtanDown_exact q11EdgeS003G026082F02AtanUp_exact q11EdgeS003G026082F02AtanH0_exact q11EdgeS003G026082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02AtanDown = N3.frac (83116555563) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082F02AtanUp = N3.frac (20779138891) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082F02AtanH0 = N3.frac (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e643310a5ed1d519
  have hBridge7 : q11EdgeS003G026082F02AtanP6 = N3.frac (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27525128b20a422e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (83116555563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83116555563 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (83116555563 : Int) * (992278960949531659097744169402172119175314729358431828851653246349252881217527634466284132969185790274419390150675186465557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (82474809391757655382225227704074923436324504440732406445296143534597004005254474719604858988078610904213844259023169077829853976243591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) = N3.frac (82474809391757655382225227704074923436324504440732406445296143534597004005254474719604858988078610904213844259023169077829853976243591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (83116555563 : Int) * (108705232100595841221831311165728022042117321141017451652065807702541624856689131385092969705980952419153329970380749389995824721681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) = N3.frac (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat)) = N3.frac (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((82474809391757655382225227704074923436324504440732406445296143534597004005254474719604858988078610904213844259023169077829853976243591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) - ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat))) = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((82474809391757655382225227704074923436324504440732406445296143534597004005254474719604858988078610904213844259023169077829853976243591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (9035204463877985442321067983119375445409733048782091578591593849640774338721304100987286966487841605166217015899624700939166321817607847261403 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1296177045039385690922479036530567557923150144733851184837766122660375656109200415564744404955810277450021650487299157172001409675133882902964532747492361174363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) + ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat))) = N3.frac (1296177045039385690922479036530567557923150144733851184837766122660375656109200415564744404955810277450021650487299157172001409675133882902964532747492361174363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20779138891 : Int) * 1099511627776 - (83116555563 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G026082F02AtanUp - q11EdgeS003G026082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1296177045039385690922479036530567557923150144733851184837766122660375656109200415564744404955810277450021650487299157172001409675133882902964532747492361174363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) + ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F02AtanUp - q11EdgeS003G026082F02AtanDown)) = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082F02AtanSeries.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba4be88a3402201
  have hBridge52 : q11EdgeS003G026082F02AtanSeries.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c5b56b538f15c83
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) - ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat))) = q11EdgeS003G026082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanH0) + ((q11EdgeS003G026082F02AtanDown * q11EdgeS003G026082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F02AtanUp - q11EdgeS003G026082F02AtanDown)) = q11EdgeS003G026082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b658155357f40806 : q11EdgeS003G026082F02AtanShifted.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b544c4e9c48a082b : q11EdgeS003G026082F02AtanShifted.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanShifted_exact : atanS q11EdgeS003G026082F02AtanReduced = q11EdgeS003G026082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082F02AtanReduced q11EdgeS003G026082F02AtanRatio q11EdgeS003G026082F02AtanIndex q11EdgeS003G026082F02AtanSeries q11EdgeS003G026082F02AtanShifted
    q11EdgeS003G026082F02AtanIndex_exact q11EdgeS003G026082F02AtanRatio_exact q11EdgeS003G026082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02AtanSeries.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba4be88a3402201
  have hBridge5 : q11EdgeS003G026082F02AtanSeries.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c5b56b538f15c83
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G026082F02AtanSeries.lo) = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G026082F02AtanSeries.hi) = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G026082F02AtanShifted.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b658155357f40806
  have hBridge17 : q11EdgeS003G026082F02AtanShifted.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b544c4e9c48a082b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G026082F02AtanSeries.lo) = q11EdgeS003G026082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G026082F02AtanSeries.hi) = q11EdgeS003G026082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G026082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c9866b8e63175fcf : q11EdgeS003G026082F02AtanPositive.lo = N3.frac (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_561c976dd3947fa2 : q11EdgeS003G026082F02AtanPositive.hi = N3.frac (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F02AtanPositive_exact : atanP q11EdgeS003G026082F02AtanMagnitude = q11EdgeS003G026082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082F02AtanMagnitude q11EdgeS003G026082F02AtanReduced q11EdgeS003G026082F02AtanShifted q11EdgeS003G026082F02AtanPositive
    q11EdgeS003G026082F02AtanReduced_exact q11EdgeS003G026082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02AtanMagnitude = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (1553012189694080850509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435613682306580850508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082F02AtanShifted.lo = N3.frac (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b658155357f40806
  have hBridge24 : q11EdgeS003G026082F02AtanShifted.hi = N3.frac (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b544c4e9c48a082b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1296177045055010042416810577648632452058264942094122918541804303270425736692125401117537331884512409495854427802954090962264049822725600021239370615450343505243 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F02AtanShifted.hi) = N3.frac (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1296177045039378733815041850481776970700803142814758219343318560449860140581936192168503589551652517239057454849263179184899166964114159744896733189449969894053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F02AtanShifted.lo) = N3.frac (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082F02AtanPositive.lo = N3.frac (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9866b8e63175fcf
  have hBridge46 : q11EdgeS003G026082F02AtanPositive.hi = N3.frac (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_561c976dd3947fa2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F02AtanShifted.hi) = q11EdgeS003G026082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F02AtanShifted.lo) = q11EdgeS003G026082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082F02AtanValue_exact : atanI q11EdgeS003G026082F02AtanArgument = q11EdgeS003G026082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082F02AtanArgument q11EdgeS003G026082F02AtanMagnitude q11EdgeS003G026082F02AtanPositive q11EdgeS003G026082F02AtanValue
    q11EdgeS003G026082F02AtanMagnitude_exact q11EdgeS003G026082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02AtanArgument = N3.frac (1553012189694080850509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (1553012189694080850509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553012189694080850509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F02AtanPositive.lo = N3.frac (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9866b8e63175fcf
  have hBridge10 : q11EdgeS003G026082F02AtanPositive.hi = N3.frac (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_561c976dd3947fa2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1644150052144 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80067071765272876349294619847508728531752755215055669723405615570526186409704477818416567428547627934984924812746181022082436859402503887512502986945755128901416527748661248 rfl
  have hInt13 : (489974562151435957816827689956004224258439773865101564103785946486360402468436873946294530053017847504641737502942956806993757141737429336007093032250782320562577633180718673 : Int) * 1099511627776 < ((1644150052144 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 247599328085130924839025668804933946605133113593855115703871850375896806610403445125398768813275378195818832268422582085940210520840623957125682624750782471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G026082F02AtanPositive.lo) = N3.frac (1644150052144) 1099511627776 := root129_rdn_cert (1644150052144 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1644150052146 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80212974684399055650323227270042944695516399232599335740563379654400923922216430183882862123731366757967097091648938698748547870617113403609590165271535807319828135344603135 rfl
  have hInt17 : (489974562151734101369372560483066444553700638752870703047068446791795749168060695833922949002433494317251991799388180842190410564186490625079742535974820027259943060750920111 : Int) * 1099511627776 ≤ (1644150052146 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 247453425166004745537997061382399730441369469576311449686714086292022069097891492759932474118091639372836659989519824409274099509626014441028595446425001792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G026082F02AtanPositive.hi) = N3.frac (1644150052146) 1099511627776 := root129_rup_cert (1644150052146 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082F02AtanValue.lo = N3.frac (102759378259) (68719476736) := rfl
  have hBridge20 : q11EdgeS003G026082F02AtanValue.hi = N3.frac (822075026073) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644150052144 : Int) * 68719476736 = (102759378259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082F02AtanPositive.lo) = q11EdgeS003G026082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644150052146 : Int) * 549755813888 = (822075026073 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082F02AtanPositive.hi) = q11EdgeS003G026082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082F02 : EV := ⟨⟨((921431708849 : Rat) / 274877906944), ((460715854457 : Rat) / 137438953472)⟩, ⟨((3473664145411 : Rat) / 2199023255552), ((1736832072759 : Rat) / 1099511627776)⟩, ⟨((102759378259 : Rat) / 68719476736), ((822075026073 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G026082F02AtU_exact : edge q11EdgeS003G026082F02U q11EdgeS003G026082Y = q11EdgeS003G026082F02 := by
  refine q11Edge082_exact q11EdgeS003G026082F02U q11EdgeS003G026082Y q11EdgeS003G026082F02LogArgument q11EdgeS003G026082F02AtanArgument q11EdgeS003G026082F02LogValue q11EdgeS003G026082F02AtanValue q11EdgeS003G026082F02
    q11EdgeS003G026082F02LogArgument_exact q11EdgeS003G026082F02AtanArgument_exact q11EdgeS003G026082F02LogValue_exact q11EdgeS003G026082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F02U = N3.frac (1553012189694080850509) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (1553012189694080850509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1553012189694080850509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082F02LogValue.lo = N3.frac (3473664145411) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G026082F02LogValue.hi = N3.frac (1736832072759) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3473664145411 : Int) * (2199023255552 : Int) = (3473664145411 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) = N3.frac (3473664145411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1736832072759 : Int) * (1099511627776 : Int) = (1736832072759 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) = N3.frac (1736832072759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082F02AtanValue.lo = N3.frac (102759378259) (68719476736) := rfl
  have hBridge37 : q11EdgeS003G026082F02AtanValue.hi = N3.frac (822075026073) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3473664145411 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1274640889859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) - (1 : Rat)) = N3.frac (1274640889859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1553012189694080850509 : Int) * (1274640889859 : Int) * (705688900783233404898545500160000 : Int) = (1979532839433537324277883313088231 : Int) * 320910158181156205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) - (1 : Rat))) = N3.frac (1979532839433537324277883313088231) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (137829863434225274394247168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (102759378259 : Int) * (137829863434225274394247168 : Int) = (75398735172963239927265625 : Int) * 64182031636231241 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.lo) = N3.frac (75398735172963239927265625) (137829863434225274394247168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (137829863434225274394247168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1979532839433537324277883313088231 : Int) * 137829863434225274394247168 + (75398735172963239927265625 : Int) * 705688900783233404898545500160000) * (705688900783233404898545500160000 : Int) = (2365574363519109112705483313088231 : Int) * 705688900783233404898545500160000 * 137829863434225274394247168 := rfl
  have hBridge57 : ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.lo)) = N3.frac (2365574363519109112705483313088231) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1736832072759 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (637320444983 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) - (1 : Rat)) = N3.frac (637320444983) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1553012189694080850509 : Int) * (637320444983 : Int) * (352844450391616702449272750080000 : Int) = (989766419799854814287574982046347 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) - (1 : Rat))) = N3.frac (989766419799854814287574982046347) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (822075026073 : Int) * (1102638907473802195153977344 : Int) = (603189881384439660089296875 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.hi) = N3.frac (603189881384439660089296875) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((989766419799854814287574982046347 : Int) * 1102638907473802195153977344 + (603189881384439660089296875 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (1182787181842875505516149982046347 : Int) * 352844450391616702449272750080000 * 1102638907473802195153977344 := rfl
  have hBridge77 : ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.hi)) = N3.frac (1182787181842875505516149982046347) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (705688900783233404898545500160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3685726835396 : Int) * 705688900783233404898545500160000 ≤ (2365574363519109112705483313088231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202128979010970106413500654944256 rfl
  have hInt80 : (2365574363519109112705483313088231 : Int) * 1099511627776 < ((3685726835396 : Int)+1) * 705688900783233404898545500160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503559921772263298485044845215743 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.lo))) = N3.frac (3685726835396) 1099511627776 := root129_rdn_cert (3685726835396 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3685726835656 : Int)-1) * 352844450391616702449272750080000 < (1182787181842875505516149982046347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326704280577192507954117342134271 rfl
  have hInt84 : (1182787181842875505516149982046347 : Int) * 1099511627776 ≤ (3685726835656 : Int) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26140169814424194495155407945728 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.hi))) = N3.frac (3685726835656) 1099511627776 := root129_rup_cert (3685726835656 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082F02.g.lo = N3.frac (921431708849) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3685726835396 : Int) * 274877906944 = (921431708849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.lo))) = q11EdgeS003G026082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082F02.g.hi = N3.frac (460715854457) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3685726835656 : Int) * 137438953472 = (460715854457 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F02AtanValue.hi))) = q11EdgeS003G026082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082F02.l.lo = N3.frac (3473664145411) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3473664145411 : Int) * 2199023255552 = (3473664145411 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.lo) = q11EdgeS003G026082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082F02.l.hi = N3.frac (1736832072759) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1736832072759 : Int) * 1099511627776 = (1736832072759 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F02LogValue.hi) = q11EdgeS003G026082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082F02.a.lo = N3.frac (102759378259) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (102759378259 : Int) * 68719476736 = (102759378259 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS003G026082F02AtanValue.lo = q11EdgeS003G026082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082F02.a.hi = N3.frac (822075026073) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (822075026073 : Int) * 549755813888 = (822075026073 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G026082F02AtanValue.hi = q11EdgeS003G026082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082F02_exact : edge (q11EdgeS003G026082X + frequencyEdge 2) q11EdgeS003G026082Y = q11EdgeS003G026082F02 := by
  rw [q11EdgeS003G026082F02U_exact]
  exact q11EdgeS003G026082F02AtU_exact

end Li2Lean.P0.Q11Data
end
