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
def q11EdgeS003G026082F04U : Rat := ((2194832506056393260509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082F04LogArgument : Rat := ((4831072139178600450647295060938835938939081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082F04AtanArgument : Rat := ((2194832506056393260509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082F04U_exact : q11EdgeS003G026082X + frequencyEdge 4 = q11EdgeS003G026082F04U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 2 + (9 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (2194832506056393260509 : Int) * 320910158181156205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G026082X + frequencyEdge 4) = N3.frac (2194832506056393260509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082F04U = N3.frac (2194832506056393260509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2194832506056393260509 : Int) * 320910158181156205000 = (2194832506056393260509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X + frequencyEdge 4) = q11EdgeS003G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082F04LogArgument_exact : q11EdgeS003G026082F04U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082F04LogArgument := by
  have hBridge1 : q11EdgeS003G026082F04U = N3.frac (2194832506056393260509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194832506056393260509 : Int) * (2194832506056393260509 : Int) * (102983329623854696771278350610002025000000 : Int) = (4817289729641787558572138810938835938939081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082F04U * q11EdgeS003G026082F04U) = N3.frac (4817289729641787558572138810938835938939081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04U ^ 2) = (q11EdgeS003G026082F04U * q11EdgeS003G026082F04U) := pow_two q11EdgeS003G026082F04U
  have hBridge8 : (q11EdgeS003G026082F04U ^ 2) = N3.frac (4817289729641787558572138810938835938939081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4817289729641787558572138810938835938939081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082F04U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082F04LogArgument = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 = (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082F04U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082F04AtanArgument_exact : q11EdgeS003G026082F04U / q11EdgeS003G026082Y = q11EdgeS003G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G026082F04U = N3.frac (2194832506056393260509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2194832506056393260509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (2194832506056393260509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082F04U / q11EdgeS003G026082Y) = N3.frac (2194832506056393260509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082F04AtanArgument = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2194832506056393260509 : Int) * 117398507387500000000 = (2194832506056393260509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082F04U / q11EdgeS003G026082Y) = q11EdgeS003G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082F04LogK : Int := 6
def q11EdgeS003G026082F04LogDown : Rat := ((805928373773 : Rat) / 1099511627776)
def q11EdgeS003G026082F04LogUp : Rat := ((402964186887 : Rat) / 549755813888)
def q11EdgeS003G026082F04LogY : Rat := ((-293583254003 : Rat) / 1905440001549)
theorem q11EdgeS003G026082F04LogK_exact : logRed q11EdgeS003G026082F04LogArgument = q11EdgeS003G026082F04LogK := by
  have hBridge1 : q11EdgeS003G026082F04LogArgument = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27582917178695513128869341720113603155321 : Int) * 4831072139178600450647295060938835938939081 + (-1293947896091329761981002891255813762781872 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082F04LogArgument.num = (4831072139178600450647295060938835938939081 : Int) ∧ q11EdgeS003G026082F04LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (27582917178695513128869341720113603155321) (-1293947896091329761981002891255813762781872) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4831072139178600450647295060938835938939081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4831072139178600450647295060938835938939081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4831072139178600450647295060938835938939081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3295466547963350296680907219520064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4831072139178600450647295060938835938939081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082F04LogArgument / pow2z (5 : Int)) = N3.frac (4831072139178600450647295060938835938939081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3295466547963350296680907219520064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295466547963350296680907219520064799999999 rfl
  have hInt41 : (4 : Int) * 3295466547963350296680907219520064800000000 < (4831072139178600450647295060938835938939081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311350225682400165218256304736248616817242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G026082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4831072139178600450647295060938835938939081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G026082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G026082F04LogDown_exact : rdn (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK) = q11EdgeS003G026082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogArgument = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6590933095926700593361814439040129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4831072139178600450647295060938835938939081 : Int) * 1 * (6590933095926700593361814439040129600000000 : Int) = (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK) = N3.frac (4831072139178600450647295060938835938939081) (6590933095926700593361814439040129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6590933095926700593361814439040129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (805928373773 : Int) * 6590933095926700593361814439040129600000000 ≤ (4831072139178600450647295060938835938939081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4695385459173275452022726382357312011513856 rfl
  have hInt18 : (4831072139178600450647295060938835938939081 : Int) * 1099511627776 < ((805928373773 : Int)+1) * 6590933095926700593361814439040129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895547636753425141339088056682817588486143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK)) = N3.frac (805928373773) 1099511627776 := root129_rdn_cert (805928373773 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F04LogDown = N3.frac (805928373773) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805928373773 : Int) * 1099511627776 = (805928373773 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK)) = q11EdgeS003G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F04LogUp_exact : rup (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK) = q11EdgeS003G026082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogArgument = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6590933095926700593361814439040129600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4831072139178600450647295060938835938939081 : Int) * 1 * (6590933095926700593361814439040129600000000 : Int) = (4831072139178600450647295060938835938939081 : Int) * 102983329623854696771278350610002025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK) = N3.frac (4831072139178600450647295060938835938939081) (6590933095926700593361814439040129600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6590933095926700593361814439040129600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((805928373774 : Int)-1) * 6590933095926700593361814439040129600000000 < (4831072139178600450647295060938835938939081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4695385459173275452022726382357312011513855 rfl
  have hInt18 : (4831072139178600450647295060938835938939081 : Int) * 1099511627776 ≤ (805928373774 : Int) * 6590933095926700593361814439040129600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1895547636753425141339088056682817588486144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK)) = N3.frac (805928373774) 1099511627776 := root129_rup_cert (805928373774 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F04LogUp = N3.frac (402964186887) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (805928373774 : Int) * 549755813888 = (402964186887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082F04LogArgument / pow2z q11EdgeS003G026082F04LogK)) = q11EdgeS003G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F04LogY_exact : logCoordinate q11EdgeS003G026082F04LogDown = q11EdgeS003G026082F04LogY := by
  have hBridge1 : q11EdgeS003G026082F04LogDown = N3.frac (805928373773) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((805928373773 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-293583254003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082F04LogDown - (1 : Rat)) = N3.frac (-293583254003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((805928373773 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1905440001549 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082F04LogDown + (1 : Rat)) = N3.frac (1905440001549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-293583254003 : Int) * 1099511627776 * (1905440001549 : Int) = (-293583254003 : Int) * 1099511627776 * (1905440001549 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082F04LogDown - (1 : Rat)) / (q11EdgeS003G026082F04LogDown + (1 : Rat))) = N3.frac (-293583254003) (1905440001549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082F04LogDown = ((q11EdgeS003G026082F04LogDown - (1 : Rat)) / (q11EdgeS003G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082F04LogDown = N3.frac (-293583254003) (1905440001549) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt23 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-293583254003 : Int) * 1905440001549 = (-293583254003 : Int) * 1905440001549 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082F04LogDown = q11EdgeS003G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082F04LogH0 : Rat := ((3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804 : Rat) / 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895)
def q11EdgeS003G026082F04LogH1 : Rat := ((359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101 : Rat) / 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895)
def q11EdgeS003G026082F04LogH2 : Rat := ((59505982950675452506628428252490647838285704439050487653027017350803807904 : Rat) / 292477087713155787107502068909113221123240230886845587356382522942019477895)
def q11EdgeS003G026082F04LogH3 : Rat := ((2344940698317928577286729089523065327673855471385 : Rat) / 16111326127886034653676393476115781329479224082979)
def q11EdgeS003G026082F04LogH4 : Rat := ((502635033800154252914932 : Rat) / 4437524177170398260710379)
def q11EdgeS003G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F04LogP1 : Rat := ((86191127030990015524009 : Rat) / 3630701599503053122399401)
def q11EdgeS003G026082F04LogP2 : Rat := ((7428910378872257728484043598464318814855432081 : Rat) / 13181994104634028353007958298640184724119365158801)
def q11EdgeS003G026082F04LogP3 : Rat := ((640306158167218930620222568080834446361952452158186587875251324332729 : Rat) / 47859887080334583344863974912400345274712037781483823385589867390512278201)
def q11EdgeS003G026082F04LogP4 : Rat := ((55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561 : Rat) / 173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601)
def q11EdgeS003G026082F04LogP5 : Rat := ((4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049 : Rat) / 630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001)
def q11EdgeS003G026082F04LogP6 : Rat := ((409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441 : Rat) / 2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401)
theorem q11EdgeS003G026082F04LogH6_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 6 0 = q11EdgeS003G026082F04LogH6 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082F04LogH5_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 5 1 = q11EdgeS003G026082F04LogH5 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3630701599503053122399401 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH6)) = q11EdgeS003G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 5 0 q11EdgeS003G026082F04LogH6 q11EdgeS003G026082F04LogH5 q11EdgeS003G026082F04LogH6_exact hBridge32
theorem q11EdgeS003G026082F04LogH4_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 4 2 = q11EdgeS003G026082F04LogH4 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH4 = N3.frac (502635033800154252914932) (4437524177170398260710379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39937717594533584346393411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (1 : Int) * (39937717594533584346393411 : Int) = (86191127030990015524009 : Int) * 3630701599503053122399401 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH5) = N3.frac (86191127030990015524009) (39937717594533584346393411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39937717594533584346393411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4437524177170398260710379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39937717594533584346393411 + (86191127030990015524009 : Int) * 9) * (4437524177170398260710379 : Int) = (502635033800154252914932 : Int) * 9 * 39937717594533584346393411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH5)) = N3.frac (502635033800154252914932) (4437524177170398260710379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4437524177170398260710379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4437524177170398260710379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (502635033800154252914932 : Int) * 4437524177170398260710379 = (502635033800154252914932 : Int) * 4437524177170398260710379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH5)) = q11EdgeS003G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 4 1 q11EdgeS003G026082F04LogH5 q11EdgeS003G026082F04LogH4 q11EdgeS003G026082F04LogH5_exact hBridge32
theorem q11EdgeS003G026082F04LogH3_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 3 3 = q11EdgeS003G026082F04LogH3 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH3 = N3.frac (2344940698317928577286729089523065327673855471385) (16111326127886034653676393476115781329479224082979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH4 = N3.frac (502635033800154252914932) (4437524177170398260710379) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4437524177170398260710379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (502635033800154252914932 : Int) * (16111326127886034653676393476115781329479224082979 : Int) = (43322680048495055332958592935096566319680602388 : Int) * 3630701599503053122399401 * 4437524177170398260710379 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH4) = N3.frac (43322680048495055332958592935096566319680602388) (16111326127886034653676393476115781329479224082979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16111326127886034653676393476115781329479224082979 + (43322680048495055332958592935096566319680602388 : Int) * 7) * (16111326127886034653676393476115781329479224082979 : Int) = (2344940698317928577286729089523065327673855471385 : Int) * 7 * 16111326127886034653676393476115781329479224082979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH4)) = N3.frac (2344940698317928577286729089523065327673855471385) (16111326127886034653676393476115781329479224082979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2344940698317928577286729089523065327673855471385 : Int) * 16111326127886034653676393476115781329479224082979 = (2344940698317928577286729089523065327673855471385 : Int) * 16111326127886034653676393476115781329479224082979 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH4)) = q11EdgeS003G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 3 2 q11EdgeS003G026082F04LogH4 q11EdgeS003G026082F04LogH3 q11EdgeS003G026082F04LogH4_exact hBridge32
theorem q11EdgeS003G026082F04LogH2_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 2 4 = q11EdgeS003G026082F04LogH2 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH2 = N3.frac (59505982950675452506628428252490647838285704439050487653027017350803807904) (292477087713155787107502068909113221123240230886845587356382522942019477895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH3 = N3.frac (2344940698317928577286729089523065327673855471385) (16111326127886034653676393476115781329479224082979) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16111326127886034653676393476115781329479224082979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58495417542631157421500413781822644224648046177369117471276504588403895579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (2344940698317928577286729089523065327673855471385 : Int) * (58495417542631157421500413781822644224648046177369117471276504588403895579 : Int) = (202113081608859017025602894133600722727531652336274036350102552479982465 : Int) * 3630701599503053122399401 * 16111326127886034653676393476115781329479224082979 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH3) = N3.frac (202113081608859017025602894133600722727531652336274036350102552479982465) (58495417542631157421500413781822644224648046177369117471276504588403895579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58495417542631157421500413781822644224648046177369117471276504588403895579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292477087713155787107502068909113221123240230886845587356382522942019477895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58495417542631157421500413781822644224648046177369117471276504588403895579 + (202113081608859017025602894133600722727531652336274036350102552479982465 : Int) * 5) * (292477087713155787107502068909113221123240230886845587356382522942019477895 : Int) = (59505982950675452506628428252490647838285704439050487653027017350803807904 : Int) * 5 * 58495417542631157421500413781822644224648046177369117471276504588403895579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH3)) = N3.frac (59505982950675452506628428252490647838285704439050487653027017350803807904) (292477087713155787107502068909113221123240230886845587356382522942019477895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292477087713155787107502068909113221123240230886845587356382522942019477895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292477087713155787107502068909113221123240230886845587356382522942019477895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59505982950675452506628428252490647838285704439050487653027017350803807904 : Int) * 292477087713155787107502068909113221123240230886845587356382522942019477895 = (59505982950675452506628428252490647838285704439050487653027017350803807904 : Int) * 292477087713155787107502068909113221123240230886845587356382522942019477895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH3)) = q11EdgeS003G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 2 3 q11EdgeS003G026082F04LogH3 q11EdgeS003G026082F04LogH2 q11EdgeS003G026082F04LogH3_exact hBridge32
theorem q11EdgeS003G026082F04LogH1_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 1 5 = q11EdgeS003G026082F04LogH1 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH1 = N3.frac (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101) (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH2 = N3.frac (59505982950675452506628428252490647838285704439050487653027017350803807904) (292477087713155787107502068909113221123240230886845587356382522942019477895) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292477087713155787107502068909113221123240230886845587356382522942019477895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (59505982950675452506628428252490647838285704439050487653027017350803807904 : Int) * (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) = (5128887735605593998194126354633505277658923637618227778657978482441363606818972411979431135967136 : Int) * 3630701599503053122399401 * 292477087713155787107502068909113221123240230886845587356382522942019477895 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH2) = N3.frac (5128887735605593998194126354633505277658923637618227778657978482441363606818972411979431135967136) (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 + (5128887735605593998194126354633505277658923637618227778657978482441363606818972411979431135967136 : Int) * 3) * (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) = (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101 : Int) * 3 * 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH2)) = N3.frac (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101) (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101 : Int) * 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 = (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101 : Int) * 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH2)) = q11EdgeS003G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 1 4 q11EdgeS003G026082F04LogH2 q11EdgeS003G026082F04LogH1 q11EdgeS003G026082F04LogH2_exact hBridge32
theorem q11EdgeS003G026082F04LogH0_exact : hsum (q11EdgeS003G026082F04LogY ^ 2) 0 6 = q11EdgeS003G026082F04LogH0 := by
  have hBridge1 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt2 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge6 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge8 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F04LogH0 = N3.frac (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804) (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F04LogH1 = N3.frac (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101) (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895) := rfl
  have hInt19 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (86191127030990015524009 : Int) * (359094564461655421262093408678181491116625875738915073316785972418852454243641543575464517696214101 : Int) * (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) = (30950765221652575171493545331975232336348752237770855543530533706458254768680921685816617114531297641290853886676969850909 : Int) * 3630701599503053122399401 * 1061897030178149481791697846970643957516900856303890536614383981809233271910467713490455259680740895 := rfl
  have hBridge23 : ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH1) = N3.frac (30950765221652575171493545331975232336348752237770855543530533706458254768680921685816617114531297641290853886676969850909) (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 + (30950765221652575171493545331975232336348752237770855543530533706458254768680921685816617114531297641290853886676969850909 : Int) * 1) * (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) = (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804 : Int) * 1 * 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH1)) = N3.frac (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804) (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804 : Int) * 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 = (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804 : Int) * 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F04LogY ^ 2) * q11EdgeS003G026082F04LogH1)) = q11EdgeS003G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 0 5 q11EdgeS003G026082F04LogH1 q11EdgeS003G026082F04LogH0 q11EdgeS003G026082F04LogH1_exact hBridge32
theorem q11EdgeS003G026082F04LogP0_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F04LogP0 := by
  have hBridge1 : q11EdgeS003G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082F04LogP1_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F04LogP1 := by
  have hBridge1 : q11EdgeS003G026082F04LogP1 = N3.frac (86191127030990015524009) (3630701599503053122399401) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (86191127030990015524009 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP0 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86191127030990015524009 : Int) * 3630701599503053122399401 = (86191127030990015524009 : Int) * 3630701599503053122399401 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP0 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 0 q11EdgeS003G026082F04LogP0 q11EdgeS003G026082F04LogP1 q11EdgeS003G026082F04LogP0_exact hBridge19
theorem q11EdgeS003G026082F04LogP2_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F04LogP2 := by
  have hBridge1 : q11EdgeS003G026082F04LogP2 = N3.frac (7428910378872257728484043598464318814855432081) (13181994104634028353007958298640184724119365158801) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP1 = N3.frac (86191127030990015524009) (3630701599503053122399401) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13181994104634028353007958298640184724119365158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86191127030990015524009 : Int) * (86191127030990015524009 : Int) * (13181994104634028353007958298640184724119365158801 : Int) = (7428910378872257728484043598464318814855432081 : Int) * 3630701599503053122399401 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP1 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (7428910378872257728484043598464318814855432081) (13181994104634028353007958298640184724119365158801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13181994104634028353007958298640184724119365158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13181994104634028353007958298640184724119365158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7428910378872257728484043598464318814855432081 : Int) * 13181994104634028353007958298640184724119365158801 = (7428910378872257728484043598464318814855432081 : Int) * 13181994104634028353007958298640184724119365158801 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP1 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 1 q11EdgeS003G026082F04LogP1 q11EdgeS003G026082F04LogP2 q11EdgeS003G026082F04LogP1_exact hBridge19
theorem q11EdgeS003G026082F04LogP3_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F04LogP3 := by
  have hBridge1 : q11EdgeS003G026082F04LogP3 = N3.frac (640306158167218930620222568080834446361952452158186587875251324332729) (47859887080334583344863974912400345274712037781483823385589867390512278201) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP2 = N3.frac (7428910378872257728484043598464318814855432081) (13181994104634028353007958298640184724119365158801) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (13181994104634028353007958298640184724119365158801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47859887080334583344863974912400345274712037781483823385589867390512278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7428910378872257728484043598464318814855432081 : Int) * (86191127030990015524009 : Int) * (47859887080334583344863974912400345274712037781483823385589867390512278201 : Int) = (640306158167218930620222568080834446361952452158186587875251324332729 : Int) * 13181994104634028353007958298640184724119365158801 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP2 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (640306158167218930620222568080834446361952452158186587875251324332729) (47859887080334583344863974912400345274712037781483823385589867390512278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47859887080334583344863974912400345274712037781483823385589867390512278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47859887080334583344863974912400345274712037781483823385589867390512278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640306158167218930620222568080834446361952452158186587875251324332729 : Int) * 47859887080334583344863974912400345274712037781483823385589867390512278201 = (640306158167218930620222568080834446361952452158186587875251324332729 : Int) * 47859887080334583344863974912400345274712037781483823385589867390512278201 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP2 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 2 q11EdgeS003G026082F04LogP2 q11EdgeS003G026082F04LogP3 q11EdgeS003G026082F04LogP2_exact hBridge19
theorem q11EdgeS003G026082F04LogP4_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F04LogP4 := by
  have hBridge1 : q11EdgeS003G026082F04LogP4 = N3.frac (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561) (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP3 = N3.frac (640306158167218930620222568080834446361952452158186587875251324332729) (47859887080334583344863974912400345274712037781483823385589867390512278201) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (47859887080334583344863974912400345274712037781483823385589867390512278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640306158167218930620222568080834446361952452158186587875251324332729 : Int) * (86191127030990015524009 : Int) * (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 : Int) = (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561 : Int) * 47859887080334583344863974912400345274712037781483823385589867390512278201 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP3 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561) (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561 : Int) * 173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 = (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561 : Int) * 173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP3 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 3 q11EdgeS003G026082F04LogP3 q11EdgeS003G026082F04LogP4 q11EdgeS003G026082F04LogP3_exact hBridge19
theorem q11EdgeS003G026082F04LogP5_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F04LogP5 := by
  have hBridge1 : q11EdgeS003G026082F04LogP5 = N3.frac (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049) (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP4 = N3.frac (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561) (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55188709417315951867612468936972229335893520154671263610601774286492487891346707913203990561 : Int) * (86191127030990015524009 : Int) * (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 : Int) = (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049 : Int) * 173764968574606278838641465867923556684583776486091178718717378841510899039894716752983587947757601 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP4 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049) (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049 : Int) * 630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 = (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049 : Int) * 630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP4 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 4 q11EdgeS003G026082F04LogP4 q11EdgeS003G026082F04LogP5 q11EdgeS003G026082F04LogP4_exact hBridge19
theorem q11EdgeS003G026082F04LogP6_exact : (q11EdgeS003G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F04LogP6 := by
  have hBridge1 : q11EdgeS003G026082F04LogP6 = N3.frac (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441) (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401) := rfl
  have hBridge2 : q11EdgeS003G026082F04LogP5 = N3.frac (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049) (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001) := rfl
  have hBridge3 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hInt4 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge8 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge10 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge9.trans hBridge8
  have hInt11 : (630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4756777064064274168139916538105031462902669731024991675180148456043045725881867942009665063237459679435358304879049 : Int) * (86191127030990015524009 : Int) * (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 : Int) = (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441 : Int) * 630888749341420777379984913818621426082433080894148218329099760532394428853386553692433735184007736912843431092202655597001 * 3630701599503053122399401 := rfl
  have hBridge15 : (q11EdgeS003G026082F04LogP5 * (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441) (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441 : Int) * 2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 = (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441 : Int) * 2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 := rfl
  have hBridge19 : (q11EdgeS003G026082F04LogP5 * (q11EdgeS003G026082F04LogY ^ 2)) = q11EdgeS003G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04LogY ^ 2) 5 q11EdgeS003G026082F04LogP5 q11EdgeS003G026082F04LogP6 q11EdgeS003G026082F04LogP5_exact hBridge19
def q11EdgeS003G026082F04LogPositive : QI := ⟨((264450177845 : Rat) / 68719476736), ((2115601422823 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F04LogPositive_exact : logPos q11EdgeS003G026082F04LogArgument q11EdgeS003G026082F04LogK = q11EdgeS003G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082F04LogArgument q11EdgeS003G026082F04LogK q11EdgeS003G026082F04LogDown q11EdgeS003G026082F04LogUp q11EdgeS003G026082F04LogY q11EdgeS003G026082F04LogH0 q11EdgeS003G026082F04LogP6 q11EdgeS003G026082F04LogPositive
    q11EdgeS003G026082F04LogDown_exact q11EdgeS003G026082F04LogUp_exact q11EdgeS003G026082F04LogY_exact q11EdgeS003G026082F04LogH0_exact q11EdgeS003G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04LogDown = N3.frac (805928373773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082F04LogUp = N3.frac (402964186887) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082F04LogY = N3.frac (-293583254003) (1905440001549) := rfl
  have hBridge7 : q11EdgeS003G026082F04LogH0 = N3.frac (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804) (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895) := rfl
  have hBridge8 : q11EdgeS003G026082F04LogP6 = N3.frac (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441) (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (805928373773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805928373772 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1905440001549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1905440001548 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-293583254003 : Int) * 1 < (0 : Int) * 1905440001549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293583254002 rfl
  have hBridge16 : q11EdgeS003G026082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082F04LogY) = N3.frac (293583254003) (1905440001549) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-293583254003) (1905440001549))
  have hInt18 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-293583254003 : Int) * (3886382011197001770271401352001328391728995357702009967554695736959979764428265416472911665461245245442000710561248754054804 : Int) * (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) = (-1140976677145939360793629477371363605622389128440237034688248027339303014225883549837067405850090525045274972613209577650538798914380412 : Int) * 1905440001549 * 3855431245975349195099907806669353159392646605464239112011165203253521509659584494787095048346713947800709856674571784203895 := rfl
  have hBridge22 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0) = N3.frac (-1140976677145939360793629477371363605622389128440237034688248027339303014225883549837067405850090525045274972613209577650538798914380412) (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1140976677145939360793629477371363605622389128440237034688248027339303014225883549837067405850090525045274972613209577650538798914380412 : Int) * (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) = (-2281953354291878721587258954742727211244778256880474069376496054678606028451767099674134811700181050090549945226419155301077597828760824 : Int) * 1 * 7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) = N3.frac (-2281953354291878721587258954742727211244778256880474069376496054678606028451767099674134811700181050090549945226419155301077597828760824) (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4364541401323510209942129921489975898453338790091526541098415805119184713302320224999513413819242366877610447071981275443165664269055611558174028484176904625149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293583254003 : Int) * (409991976186863586048568710103235884345492317252536007998070443927042862700766506780409000217493307266839660095929786558041971677100587441 : Int) * (4364541401323510209942129921489975898453338790091526541098415805119184713302320224999513413819242366877610447071981275443165664269055611558174028484176904625149 : Int) = (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 1905440001549 * 2290568791342377168608189020549527198768851897303811692929093276498876494670816470082720369920390310831580031695494902146928825281017959735219796401 := rfl
  have hBridge32 : ((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) = N3.frac (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323) (4364541401323510209942129921489975898453338790091526541098415805119184713302320224999513413819242366877610447071981275443165664269055611558174028484176904625149) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1905440001549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-293583254003 : Int) * (-293583254003 : Int) * (3630701599503053122399401 : Int) = (86191127030990015524009 : Int) * 1905440001549 * 1905440001549 := rfl
  have hBridge37 : (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) = N3.frac (86191127030990015524009) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082F04LogY ^ 2) = (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogY) := pow_two q11EdgeS003G026082F04LogY
  have hBridge39 : (q11EdgeS003G026082F04LogY ^ 2) = N3.frac (86191127030990015524009) (3630701599503053122399401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3630701599503053122399401 - (86191127030990015524009 : Int) * 1) * (3630701599503053122399401 : Int) = (3544510472472063106875392 : Int) * 1 * 3630701599503053122399401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2)) = N3.frac (3544510472472063106875392) (3630701599503053122399401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4364541401323510209942129921489975898453338790091526541098415805119184713302320224999513413819242366877610447071981275443165664269055611558174028484176904625149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3630701599503053122399401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4260929266852040682102043991280024481825841052156665461831617812749647102512028231953117331944978032380888745602899255065888106983580583165718979015946648158208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3544510472472063106875392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 3630701599503053122399401 * (4260929266852040682102043991280024481825841052156665461831617812749647102512028231953117331944978032380888745602899255065888106983580583165718979015946648158208 : Int) = (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 4364541401323510209942129921489975898453338790091526541098415805119184713302320224999513413819242366877610447071981275443165664269055611558174028484176904625149 * (3544510472472063106875392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))) = N3.frac (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323) (4260929266852040682102043991280024481825841052156665461831617812749647102512028231953117331944978032380888745602899255065888106983580583165718979015946648158208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4260929266852040682102043991280024481825841052156665461831617812749647102512028231953117331944978032380888745602899255065888106983580583165718979015946648158208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * (2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 : Int) = (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 1 * 4260929266852040682102043991280024481825841052156665461831617812749647102512028231953117331944978032380888745602899255065888106983580583165718979015946648158208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2)))) = N3.frac (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323) (2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G026082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G026082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G026082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((402964186887 : Int) * 1099511627776 - (805928373773 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (805928373773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (805928373773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (805928373773 : Int) = (1 : Int) * 1099511627776 * (805928373773 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) / q11EdgeS003G026082F04LogDown) = N3.frac (1) (805928373773) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2281953354291878721587258954742727211244778256880474069376496054678606028451767099674134811700181050090549945226419155301077597828760824 : Int) * 2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 - (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355) * (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) = (-36397834035531596001886206545226931251864583236194675132740631325450060740761694613775439426346158776531315551427023883079861933917047614847024377891771539291301 : Int) * 7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 * 2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) = N3.frac (-36397834035531596001886206545226931251864583236194675132740631325450060740761694613775439426346158776531315551427023883079861933917047614847024377891771539291301) (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-36397834035531596001886206545226931251864583236194675132740631325450060740761694613775439426346158776531315551427023883079861933917047614847024377891771539291301 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) * (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Int) = (43003234745531380787478298431347859476360553360506437315788007211485759840368450478798043842671967897914347170733098235215177707138679433484139677329812621513734860137562650219 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogK : Rat) * L2.lo)) = N3.frac (43003234745531380787478298431347859476360553360506437315788007211485759840368450478798043842671967897914347170733098235215177707138679433484139677329812621513734860137562650219) (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2281953354291878721587258954742727211244778256880474069376496054678606028451767099674134811700181050090549945226419155301077597828760824 : Int) * 2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 + (120366778484059899574808394712836372986027002384036337932001154673319993560947387942907837255079619871273113629017537873523211273213153661271614776323 : Int) * 7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355) * (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) = (-36397834022291250368639617591998007833452582207731704870496634152929933726696495322071226752626296678472557365586981383887932767829494374793577475151893913895771 : Int) * 7346292919303332370326984234349809476563952591814989365454661009392684925205463498209818771346972854586444494445295628482381382531833355 * 2130464633426020341051021995640012240912920526078332730915808906374823551256014115976558665972489016190444372801449627532944053491790291582859489507973324079104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) = N3.frac (-36397834022291250368639617591998007833452582207731704870496634152929933726696495322071226752626296678472557365586981383887932767829494374793577475151893913895771) (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (805928373773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-36397834022291250368639617591998007833452582207731704870496634152929933726696495322071226752626296678472557365586981383887932767829494374793577475151893913895771 : Int) * 805928373773 + (1 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) * (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) = (-36397834022145858347894812412242819085668615342461403433819996278003884420658749977979831144947322554685703297101125699086880000869646772949578033514608731063131 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 * 805928373773 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) / q11EdgeS003G026082F04LogDown)) = N3.frac (-36397834022145858347894812412242819085668615342461403433819996278003884420658749977979831144947322554685703297101125699086880000869646772949578033514608731063131) (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-36397834022145858347894812412242819085668615342461403433819996278003884420658749977979831144947322554685703297101125699086880000869646772949578033514608731063131 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720) * (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Int) = (43003234746807944208221711160803301798018001666808934773141780216117949221138672339197223306374486444983694229420005007765362774894557807486912760256510696278989227158897412501 : Int) * 117175554838431118757806209760200673250210628934308300200369489850615295319080776378710726628486895890474440504079729514311922942048466037057271922938532824350720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) / q11EdgeS003G026082F04LogDown)) + ((q11EdgeS003G026082F04LogK : Rat) * L2.hi)) = N3.frac (43003234746807944208221711160803301798018001666808934773141780216117949221138672339197223306374486444983694229420005007765362774894557807486912760256510696278989227158897412501) (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4231202845520 : Int) * 11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 ≤ (43003234745531380787478298431347859476360553360506437315788007211485759840368450478798043842671967897914347170733098235215177707138679433484139677329812621513734860137562650219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3837991891254323775682843307645554876583774790024158398721518901584558412585212970343255770956411084115236765586110274335073977797347089589456690160383771127204823473212882944 rfl
  have hInt115 : (43003234745531380787478298431347859476360553360506437315788007211485759840368450478798043842671967897914347170733098235215177707138679433484139677329812621513734860137562650219 : Int) * 1099511627776 < ((4231202845520 : Int)+1) * 11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7336739824752061909074981567251512503387789401251276114405759412110900506852269518165991687357234840498185676285506996545808565961852628605244687988508900872795176526787117055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogK : Rat) * L2.lo))) = N3.frac (4231202845520) 1099511627776 := root129_rdn_cert (4231202845520 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4231202845646 : Int)-1) * 11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 < (43003234746807944208221711160803301798018001666808934773141780216117949221138672339197223306374486444983694229420005007765362774894557807486912760256510696278989227158897412501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10592852091344607373907223093173697917371470069742942076156663907020303839060747176994199000798929357756098156646529912539438400362535461943418695578977941447521820369041227775 rfl
  have hInt119 : (43003234746807944208221711160803301798018001666808934773141780216117949221138672339197223306374486444983694229420005007765362774894557807486912760256510696278989227158897412501 : Int) * 1099511627776 ≤ (4231202845646 : Int) * 11174731716006385684757824874897067379971564191275434513127278313695458919437482488509247458313645924613422441871617270880882543759199718194701378148892672000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581879624661778310850601781723369462600094121532492436970614406675155080376735311515048457514716566857324285225087358341444143396664256251282682569914730552478179630958772224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) / q11EdgeS003G026082F04LogDown)) + ((q11EdgeS003G026082F04LogK : Rat) * L2.hi))) = N3.frac (4231202845646) 1099511627776 := root129_rup_cert (4231202845646 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082F04LogPositive.lo = N3.frac (264450177845) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G026082F04LogPositive.hi = N3.frac (2115601422823) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4231202845520 : Int) * 68719476736 = (264450177845 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogK : Rat) * L2.lo))) = q11EdgeS003G026082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4231202845646 : Int) * 549755813888 = (2115601422823 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082F04LogY * q11EdgeS003G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082F04LogY) * q11EdgeS003G026082F04LogP6) / ((1 : Rat) - (q11EdgeS003G026082F04LogY ^ 2))))) + ((q11EdgeS003G026082F04LogUp - q11EdgeS003G026082F04LogDown) / q11EdgeS003G026082F04LogDown)) + ((q11EdgeS003G026082F04LogK : Rat) * L2.hi))) = q11EdgeS003G026082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082F04LogValue : QI := ⟨((264450177845 : Rat) / 68719476736), ((2115601422823 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082F04LogValue_exact : logI q11EdgeS003G026082F04LogArgument = q11EdgeS003G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082F04LogArgument q11EdgeS003G026082F04LogK q11EdgeS003G026082F04LogPositive q11EdgeS003G026082F04LogValue q11EdgeS003G026082F04LogK_exact q11EdgeS003G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04LogArgument = N3.frac (4831072139178600450647295060938835938939081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (4831072139178600450647295060938835938939081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4831072139178600450647295060938835938939080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F04LogPositive.lo = N3.frac (264450177845) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G026082F04LogPositive.hi = N3.frac (2115601422823) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082F04LogValue.lo = N3.frac (264450177845) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G026082F04LogValue.hi = N3.frac (2115601422823) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (264450177845 : Int) * 68719476736 = (264450177845 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G026082F04LogPositive.lo = q11EdgeS003G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2115601422823 : Int) * 549755813888 = (2115601422823 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082F04LogPositive.hi = q11EdgeS003G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082F04AtanMagnitude : Rat := ((2194832506056393260509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082F04AtanReduced : Rat := ((117398507387500000000 : Rat) / 2194832506056393260509)
def q11EdgeS003G026082F04AtanRatio : Rat := ((117398507387500000000 : Rat) / 2194832506056393260509)
def q11EdgeS003G026082F04AtanDown : Rat := ((58811332345 : Rat) / 1099511627776)
def q11EdgeS003G026082F04AtanUp : Rat := ((29405666173 : Rat) / 549755813888)
def q11EdgeS003G026082F04AtanIndex : Nat := 0
theorem q11EdgeS003G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082F04AtanArgument = q11EdgeS003G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082F04AtanArgument = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (2194832506056393260509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194832506056393260509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082F04AtanMagnitude = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2194832506056393260509 : Int) * 117398507387500000000 = (2194832506056393260509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082F04AtanArgument = q11EdgeS003G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082F04AtanMagnitude = q11EdgeS003G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G026082F04AtanMagnitude = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (2194832506056393260509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077433998668893260508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (2194832506056393260509 : Int) = (117398507387500000000 : Int) * 1 * (2194832506056393260509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082F04AtanMagnitude) = N3.frac (117398507387500000000) (2194832506056393260509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082F04AtanReduced = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hInt14 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 2194832506056393260509 = (117398507387500000000 : Int) * 2194832506056393260509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082F04AtanMagnitude) = q11EdgeS003G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082F04AtanIndex_exact : atIdx q11EdgeS003G026082F04AtanReduced = q11EdgeS003G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G026082F04AtanReduced = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2194832506056393260509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194832506056393260508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (117398507387500000000 : Int) * 8 < (1 : Int) * 2194832506056393260509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255644446956393260508 rfl
  have hBridge13 : q11EdgeS003G026082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G026082F04AtanIndex]
theorem q11EdgeS003G026082F04AtanRatio_exact : (q11EdgeS003G026082F04AtanReduced - (q11EdgeS003G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082F04AtanReduced * ((q11EdgeS003G026082F04AtanIndex : Rat) / 4)) = q11EdgeS003G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G026082F04AtanReduced = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G026082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G026082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G026082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 1 - (0 : Int) * 2194832506056393260509) * (2194832506056393260509 : Int) = (117398507387500000000 : Int) * 2194832506056393260509 * 1 := rfl
  have hBridge16 : (q11EdgeS003G026082F04AtanReduced - ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (117398507387500000000) (2194832506056393260509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2194832506056393260509 * 1 := rfl
  have hBridge22 : (q11EdgeS003G026082F04AtanReduced * ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082F04AtanReduced * ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117398507387500000000 : Int) * 1 * (2194832506056393260509 : Int) = (117398507387500000000 : Int) * 2194832506056393260509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F04AtanReduced - ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F04AtanReduced * ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117398507387500000000) (2194832506056393260509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082F04AtanRatio = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hInt35 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2194832506056393260509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117398507387500000000 : Int) * 2194832506056393260509 = (117398507387500000000 : Int) * 2194832506056393260509 := rfl
  have hBridge38 : ((q11EdgeS003G026082F04AtanReduced - ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F04AtanReduced * ((q11EdgeS003G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082F04AtanDown_exact : rdn q11EdgeS003G026082F04AtanRatio = q11EdgeS003G026082F04AtanDown := by
  have hBridge1 : q11EdgeS003G026082F04AtanRatio = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hInt2 : 0 < (2194832506056393260509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58811332345 : Int) * 2194832506056393260509 ≤ (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811116839387037136395 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 < ((58811332345 : Int)+1) * 2194832506056393260509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383715666669356124113 rfl
  have hBridge5 : (rdn q11EdgeS003G026082F04AtanRatio) = N3.frac (58811332345) 1099511627776 := root129_rdn_cert (58811332345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58811332345 : Int) * 1099511627776 = (58811332345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082F04AtanRatio) = q11EdgeS003G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082F04AtanUp_exact : rup q11EdgeS003G026082F04AtanRatio = q11EdgeS003G026082F04AtanUp := by
  have hBridge1 : q11EdgeS003G026082F04AtanRatio = N3.frac (117398507387500000000) (2194832506056393260509) := rfl
  have hInt2 : 0 < (2194832506056393260509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58811332346 : Int)-1) * 2194832506056393260509 < (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811116839387037136394 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 ≤ (58811332346 : Int) * 2194832506056393260509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383715666669356124114 rfl
  have hBridge5 : (rup q11EdgeS003G026082F04AtanRatio) = N3.frac (58811332346) 1099511627776 := root129_rup_cert (58811332346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F04AtanUp = N3.frac (29405666173) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58811332346 : Int) * 549755813888 = (29405666173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082F04AtanRatio) = q11EdgeS003G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082F04AtanH0 : Rat := ((1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G026082F04AtanH1 : Rat := ((492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G026082F04AtanH2 : Rat := ((1221928344871045648870250844086737092309106092314406011247916534232661599893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G026082F04AtanH3 : Rat := ((144367447990372599457028916596196767742429481407199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G026082F04AtanH4 : Rat := ((13267055060451174532976711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F04AtanP1 : Rat := ((3458772812194043199025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082F04AtanP2 : Rat := ((11963109366372690026320002579687855760950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082F04AtanP3 : Rat := ((41377677425713767334076086867496063701462477042205134950073140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082F04AtanP4 : Rat := ((143115985711793985045106116604134301436161227723980258908374060531196713364603687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082F04AtanP5 : Rat := ((495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082F04AtanP6 : Rat := ((1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082F04AtanH6_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 6 0 = q11EdgeS003G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082F04AtanH5_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 5 1 = q11EdgeS003G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3458772812194043199025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH6)) = q11EdgeS003G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 5 0 q11EdgeS003G026082F04AtanH6 q11EdgeS003G026082F04AtanH5 q11EdgeS003G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_85946e9ea83729ea : q11EdgeS003G026082F04AtanH4 = N3.frac (13267055060451174532976711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanH4_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 4 2 = q11EdgeS003G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH4 = N3.frac (13267055060451174532976711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85946e9ea83729ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3458772812194043199025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3458772812194043199025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH5) = N3.frac (-3458772812194043199025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3458772812194043199025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267055060451174532976711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH5)) = N3.frac (13267055060451174532976711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267055060451174532976711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267055060451174532976711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH5)) = q11EdgeS003G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 4 1 q11EdgeS003G026082F04AtanH5 q11EdgeS003G026082F04AtanH4 q11EdgeS003G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_134daed0b7fc098b : q11EdgeS003G026082F04AtanH3 = N3.frac (144367447990372599457028916596196767742429481407199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanH3_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 3 3 = q11EdgeS003G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH3 = N3.frac (144367447990372599457028916596196767742429481407199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_134daed0b7fc098b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH4 = N3.frac (13267055060451174532976711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_85946e9ea83729ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3458772812194043199025 : Int) * (13267055060451174532976711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45887729340969920733697406102178743358262906775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH4) = N3.frac (-45887729340969920733697406102178743358262906775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45887729340969920733697406102178743358262906775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144367447990372599457028916596196767742429481407199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH4)) = N3.frac (144367447990372599457028916596196767742429481407199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144367447990372599457028916596196767742429481407199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144367447990372599457028916596196767742429481407199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH4)) = q11EdgeS003G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 3 2 q11EdgeS003G026082F04AtanH4 q11EdgeS003G026082F04AtanH3 q11EdgeS003G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_665d8bc20f9189b4 : q11EdgeS003G026082F04AtanH2 = N3.frac (1221928344871045648870250844086737092309106092314406011247916534232661599893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanH2_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 2 4 = q11EdgeS003G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH2 = N3.frac (1221928344871045648870250844086737092309106092314406011247916534232661599893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_665d8bc20f9189b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH3 = N3.frac (144367447990372599457028916596196767742429481407199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_134daed0b7fc098b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3458772812194043199025 : Int) * (144367447990372599457028916596196767742429481407199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-499334204074938306194864785621087831868049644079585346071312652624780975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH3) = N3.frac (-499334204074938306194864785621087831868049644079585346071312652624780975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-499334204074938306194864785621087831868049644079585346071312652624780975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221928344871045648870250844086737092309106092314406011247916534232661599893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH3)) = N3.frac (1221928344871045648870250844086737092309106092314406011247916534232661599893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221928344871045648870250844086737092309106092314406011247916534232661599893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221928344871045648870250844086737092309106092314406011247916534232661599893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH3)) = q11EdgeS003G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 2 3 q11EdgeS003G026082F04AtanH3 q11EdgeS003G026082F04AtanH2 q11EdgeS003G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_13d68d21eda94946 : q11EdgeS003G026082F04AtanH1 = N3.frac (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanH1_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 1 5 = q11EdgeS003G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH1 = N3.frac (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13d68d21eda94946
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH2 = N3.frac (1221928344871045648870250844086737092309106092314406011247916534232661599893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_665d8bc20f9189b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3458772812194043199025 : Int) * (1221928344871045648870250844086737092309106092314406011247916534232661599893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-845274507537847844268284656790169515122293484417283067584892841752886616155005417919902463540865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH2) = N3.frac (-845274507537847844268284656790169515122293484417283067584892841752886616155005417919902463540865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-845274507537847844268284656790169515122293484417283067584892841752886616155005417919902463540865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH2)) = N3.frac (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH2)) = q11EdgeS003G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 1 4 q11EdgeS003G026082F04AtanH2 q11EdgeS003G026082F04AtanH1 q11EdgeS003G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bf05028f2e8993c9 : q11EdgeS003G026082F04AtanH0 = N3.frac (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanH0_exact : hsum (-q11EdgeS003G026082F04AtanDown ^ 2) 0 6 = q11EdgeS003G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge8 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (-3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F04AtanH0 = N3.frac (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf05028f2e8993c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F04AtanH1 = N3.frac (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13d68d21eda94946
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3458772812194043199025 : Int) * (492567730790192381188981729468376368958102451179969506790181718565179870039172961637384339618808191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1703679875421232102525004160591051646603886388457179754895585085812198104512644549633838830209509874166773682439513213775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH1) = N3.frac (-1703679875421232102525004160591051646603886388457179754895585085812198104512644549633838830209509874166773682439513213775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1703679875421232102525004160591051646603886388457179754895585085812198104512644549633838830209509874166773682439513213775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH1)) = N3.frac (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F04AtanDown ^ 2)) * q11EdgeS003G026082F04AtanH1)) = q11EdgeS003G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F04AtanDown ^ 2) 0 5 q11EdgeS003G026082F04AtanH1 q11EdgeS003G026082F04AtanH0 q11EdgeS003G026082F04AtanH1_exact hBridge33
theorem q11EdgeS003G026082F04AtanP0_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0b7e9c395554db24 : q11EdgeS003G026082F04AtanP1 = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP1_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP1 = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b7e9c395554db24
  have hBridge2 : q11EdgeS003G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP0 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3458772812194043199025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3458772812194043199025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP0 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 0 q11EdgeS003G026082F04AtanP0 q11EdgeS003G026082F04AtanP1 q11EdgeS003G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e96cb78b1566791c : q11EdgeS003G026082F04AtanP2 = N3.frac (11963109366372690026320002579687855760950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP2_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP2 = N3.frac (11963109366372690026320002579687855760950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e96cb78b1566791c
  have hBridge2 : q11EdgeS003G026082F04AtanP1 = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b7e9c395554db24
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3458772812194043199025 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11963109366372690026320002579687855760950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP1 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (11963109366372690026320002579687855760950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11963109366372690026320002579687855760950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11963109366372690026320002579687855760950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP1 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 1 q11EdgeS003G026082F04AtanP1 q11EdgeS003G026082F04AtanP2 q11EdgeS003G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_446b904ad2785d21 : q11EdgeS003G026082F04AtanP3 = N3.frac (41377677425713767334076086867496063701462477042205134950073140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP3_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP3 = N3.frac (41377677425713767334076086867496063701462477042205134950073140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_446b904ad2785d21
  have hBridge2 : q11EdgeS003G026082F04AtanP2 = N3.frac (11963109366372690026320002579687855760950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e96cb78b1566791c
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11963109366372690026320002579687855760950625 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41377677425713767334076086867496063701462477042205134950073140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP2 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (41377677425713767334076086867496063701462477042205134950073140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41377677425713767334076086867496063701462477042205134950073140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41377677425713767334076086867496063701462477042205134950073140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP2 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 2 q11EdgeS003G026082F04AtanP2 q11EdgeS003G026082F04AtanP3 q11EdgeS003G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5c8821dbe140e94c : q11EdgeS003G026082F04AtanP4 = N3.frac (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP4_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP4 = N3.frac (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c8821dbe140e94c
  have hBridge2 : q11EdgeS003G026082F04AtanP3 = N3.frac (41377677425713767334076086867496063701462477042205134950073140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_446b904ad2785d21
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41377677425713767334076086867496063701462477042205134950073140625 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP3 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP3 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 3 q11EdgeS003G026082F04AtanP3 q11EdgeS003G026082F04AtanP4 q11EdgeS003G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9ddbcd36fc26fd2 : q11EdgeS003G026082F04AtanP5 = N3.frac (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP5_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP5 = N3.frac (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9ddbcd36fc26fd2
  have hBridge2 : q11EdgeS003G026082F04AtanP4 = N3.frac (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5c8821dbe140e94c
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143115985711793985045106116604134301436161227723980258908374060531196713364603687890625 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP4 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP4 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 4 q11EdgeS003G026082F04AtanP4 q11EdgeS003G026082F04AtanP5 q11EdgeS003G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb2232d2fcd5554e : q11EdgeS003G026082F04AtanP6 = N3.frac (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanP6_exact : (q11EdgeS003G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G026082F04AtanP6 = N3.frac (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb2232d2fcd5554e
  have hBridge2 : q11EdgeS003G026082F04AtanP5 = N3.frac (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9ddbcd36fc26fd2
  have hBridge3 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58811332345 : Int) * (58811332345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3458772812194043199025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F04AtanDown ^ 2) = (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanDown) := pow_two q11EdgeS003G026082F04AtanDown
  have hBridge10 : (q11EdgeS003G026082F04AtanDown ^ 2) = N3.frac (3458772812194043199025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (495005680370304186918280326295186888390467897491649936380237648835874127076050679903861050487109529306640625 : Int) * (3458772812194043199025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F04AtanP5 * (q11EdgeS003G026082F04AtanDown ^ 2)) = N3.frac (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F04AtanP5 * (q11EdgeS003G026082F04AtanDown ^ 2)) = q11EdgeS003G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F04AtanDown ^ 2) 5 q11EdgeS003G026082F04AtanP5 q11EdgeS003G026082F04AtanP6 q11EdgeS003G026082F04AtanP5_exact hBridge19
def q11EdgeS003G026082F04AtanSeries : QI := ⟨((1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Rat) / (9009 * 2 ^ 520)), ((1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G026082F04AtanShifted : QI := ⟨((1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Rat) / (9009 * 2 ^ 520)), ((1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G026082F04AtanPositive : QI := ⟨((4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G026082F04AtanValue : QI := ⟨((417088371185 : Rat) / 274877906944), ((834176742371 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2014953655ab429b : q11EdgeS003G026082F04AtanSeries.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5bd5505a01b5dda : q11EdgeS003G026082F04AtanSeries.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanSeries_exact : atser q11EdgeS003G026082F04AtanRatio = q11EdgeS003G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082F04AtanRatio q11EdgeS003G026082F04AtanDown q11EdgeS003G026082F04AtanUp q11EdgeS003G026082F04AtanH0 q11EdgeS003G026082F04AtanP6 q11EdgeS003G026082F04AtanSeries
    q11EdgeS003G026082F04AtanDown_exact q11EdgeS003G026082F04AtanUp_exact q11EdgeS003G026082F04AtanH0_exact q11EdgeS003G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04AtanDown = N3.frac (58811332345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082F04AtanUp = N3.frac (29405666173) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082F04AtanH0 = N3.frac (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bf05028f2e8993c9
  have hBridge7 : q11EdgeS003G026082F04AtanP6 = N3.frac (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_eb2232d2fcd5554e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58811332345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58811332345 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (58811332345 : Int) * (1787795485638806420529026982037496177263882228042194714636751348996856603953158303328710390992926007310914124494674499695793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (105142634470794519026852436560079532932733210478328592045704419536981216095397233789461106584939865959956070321411007184205883521324585 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) = N3.frac (105142634470794519026852436560079532932733210478328592045704419536981216095397233789461106584939865959956070321411007184205883521324585) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58811332345 : Int) * (1712112189146422699637314529426255766789867694086443821119341200772983923154734730785655618642145274117541572396910037051025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) = N3.frac (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat)) = N3.frac (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((105142634470794519026852436560079532932733210478328592045704419536981216095397233789461106584939865959956070321411007184205883521324585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) - ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat))) = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((105142634470794519026852436560079532932733210478328592045704419536981216095397233789461106584939865959956070321411007184205883521324585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (100691598967815767256222215753384810069651722735496638723021305266111328401995045112549295546679783339897864008588554440074117971080322265625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1652425392202606209683339103995584738512444308346869806408852882308730504758648317426812032014247518355875771333169138501317615840715766260399544816633431858605 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) + ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat))) = N3.frac (1652425392202606209683339103995584738512444308346869806408852882308730504758648317426812032014247518355875771333169138501317615840715766260399544816633431858605) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29405666173 : Int) * 1099511627776 - (58811332345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G026082F04AtanUp - q11EdgeS003G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1652425392202606209683339103995584738512444308346869806408852882308730504758648317426812032014247518355875771333169138501317615840715766260399544816633431858605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) + ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F04AtanUp - q11EdgeS003G026082F04AtanDown)) = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082F04AtanSeries.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2014953655ab429b
  have hBridge52 : q11EdgeS003G026082F04AtanSeries.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5bd5505a01b5dda
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) - ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat))) = q11EdgeS003G026082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanH0) + ((q11EdgeS003G026082F04AtanDown * q11EdgeS003G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F04AtanUp - q11EdgeS003G026082F04AtanDown)) = q11EdgeS003G026082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b6aafcb7c8b5818 : q11EdgeS003G026082F04AtanShifted.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5bb6e24f08781ce9 : q11EdgeS003G026082F04AtanShifted.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanShifted_exact : atanS q11EdgeS003G026082F04AtanReduced = q11EdgeS003G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082F04AtanReduced q11EdgeS003G026082F04AtanRatio q11EdgeS003G026082F04AtanIndex q11EdgeS003G026082F04AtanSeries q11EdgeS003G026082F04AtanShifted
    q11EdgeS003G026082F04AtanIndex_exact q11EdgeS003G026082F04AtanRatio_exact q11EdgeS003G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04AtanSeries.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2014953655ab429b
  have hBridge5 : q11EdgeS003G026082F04AtanSeries.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5bd5505a01b5dda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G026082F04AtanSeries.lo) = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G026082F04AtanSeries.hi) = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G026082F04AtanShifted.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b6aafcb7c8b5818
  have hBridge17 : q11EdgeS003G026082F04AtanShifted.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb6e24f08781ce9
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G026082F04AtanSeries.lo) = q11EdgeS003G026082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G026082F04AtanSeries.hi) = q11EdgeS003G026082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G026082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ecf1286be835b904 : q11EdgeS003G026082F04AtanPositive.lo = N3.frac (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_994d9b1d93d30f12 : q11EdgeS003G026082F04AtanPositive.hi = N3.frac (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F04AtanPositive_exact : atanP q11EdgeS003G026082F04AtanMagnitude = q11EdgeS003G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082F04AtanMagnitude q11EdgeS003G026082F04AtanReduced q11EdgeS003G026082F04AtanShifted q11EdgeS003G026082F04AtanPositive
    q11EdgeS003G026082F04AtanReduced_exact q11EdgeS003G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04AtanMagnitude = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (2194832506056393260509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2077433998668893260508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082F04AtanShifted.lo = N3.frac (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b6aafcb7c8b5818
  have hBridge24 : q11EdgeS003G026082F04AtanShifted.hi = N3.frac (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5bb6e24f08781ce9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1652425392230730042373135878008101547955650943595358927076121607406820649807913291421839300485911356038374770501348019323790368106380857073294252978957800054189 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F04AtanShifted.hi) = N3.frac (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1652425392202606070124782934602931321388453274155523049871565170910389234651119218596510866849114992362552143634989429402878099936979312317672036899306771702355 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F04AtanShifted.lo) = N3.frac (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082F04AtanPositive.lo = N3.frac (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecf1286be835b904
  have hBridge46 : q11EdgeS003G026082F04AtanPositive.hi = N3.frac (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_994d9b1d93d30f12
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F04AtanShifted.hi) = q11EdgeS003G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F04AtanShifted.lo) = q11EdgeS003G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082F04AtanValue_exact : atanI q11EdgeS003G026082F04AtanArgument = q11EdgeS003G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082F04AtanArgument q11EdgeS003G026082F04AtanMagnitude q11EdgeS003G026082F04AtanPositive q11EdgeS003G026082F04AtanValue
    q11EdgeS003G026082F04AtanMagnitude_exact q11EdgeS003G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04AtanArgument = N3.frac (2194832506056393260509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (2194832506056393260509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194832506056393260509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F04AtanPositive.lo = N3.frac (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecf1286be835b904
  have hBridge10 : q11EdgeS003G026082F04AtanPositive.hi = N3.frac (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_994d9b1d93d30f12
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1668353484740 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2776907028453792253922039046747733967920393589679987144369993951018416888947024750798105908400920319557951522469434107308963209383560275521302209290429937600112748749737951232 rfl
  have hInt13 : (4474687030057302285701135180078227477721292776203881141438613593534403968842014517664871585840683250704442263459558638889771523623793337466612266219476555565472477568255374307 : Int) * 1099511627776 < ((1668353484740 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 172090570199841956772843551124250108311579229600209924475503242499390048233946555696232117775486735619282291261084760663240617038627875080441461214838900799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G026082F04AtanPositive.lo) = N3.frac (1668353484740) 1099511627776 := root129_rdn_cert (1668353484740 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1668353484742 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2776921678441337391644996483264392801040159474587127606605490294487542903919230112925279955480146959726581280055420483695554699994497517270753467649741022905878453218101428223 rfl
  have hInt17 : (4474687030059984396716737801986936229769105956191516425475298325308153226047966291888660307877509391309391544806180743547458560552229251733271363514701188444930208677129374749 : Int) * 1099511627776 ≤ (1668353484742 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172075920212296819049886114607591275191813344693069462240006899030264033261741193569058070696260095450652533675098384276649126427690633330990202855527815494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G026082F04AtanPositive.hi) = N3.frac (1668353484742) 1099511627776 := root129_rup_cert (1668353484742 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082F04AtanValue.lo = N3.frac (417088371185) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G026082F04AtanValue.hi = N3.frac (834176742371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668353484740 : Int) * 274877906944 = (417088371185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082F04AtanPositive.lo) = q11EdgeS003G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668353484742 : Int) * 549755813888 = (834176742371 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082F04AtanPositive.hi) = q11EdgeS003G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082F04 : EV := ⟨⟨((118121510129 : Rat) / 17179869184), ((7559776648689 : Rat) / 1099511627776)⟩, ⟨((264450177845 : Rat) / 137438953472), ((2115601422823 : Rat) / 1099511627776)⟩, ⟨((417088371185 : Rat) / 274877906944), ((834176742371 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G026082F04AtU_exact : edge q11EdgeS003G026082F04U q11EdgeS003G026082Y = q11EdgeS003G026082F04 := by
  refine q11Edge082_exact q11EdgeS003G026082F04U q11EdgeS003G026082Y q11EdgeS003G026082F04LogArgument q11EdgeS003G026082F04AtanArgument q11EdgeS003G026082F04LogValue q11EdgeS003G026082F04AtanValue q11EdgeS003G026082F04
    q11EdgeS003G026082F04LogArgument_exact q11EdgeS003G026082F04AtanArgument_exact q11EdgeS003G026082F04LogValue_exact q11EdgeS003G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F04U = N3.frac (2194832506056393260509) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (2194832506056393260509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194832506056393260509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082F04LogValue.lo = N3.frac (264450177845) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G026082F04LogValue.hi = N3.frac (2115601422823) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (264450177845 : Int) * (137438953472 : Int) = (264450177845 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) = N3.frac (264450177845) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2115601422823 : Int) * (1099511627776 : Int) = (2115601422823 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) = N3.frac (2115601422823) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082F04AtanValue.lo = N3.frac (417088371185) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G026082F04AtanValue.hi = N3.frac (834176742371) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((264450177845 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (127011224373 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (127011224373) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (44105556298952087806159093760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2194832506056393260509 : Int) * (127011224373 : Int) * (44105556298952087806159093760000 : Int) = (278768363887882445801633639185857 : Int) * 320910158181156205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (278768363887882445801633639185857) (44105556298952087806159093760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (417088371185 : Int) * (551319453736901097576988672 : Int) = (306034701411266028932421875 : Int) * 64182031636231241 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.lo) = N3.frac (306034701411266028932421875) (551319453736901097576988672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (44105556298952087806159093760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (44105556298952087806159093760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((278768363887882445801633639185857 : Int) * 551319453736901097576988672 + (306034701411266028932421875 : Int) * 44105556298952087806159093760000) * (44105556298952087806159093760000 : Int) = (303251140000783728116227389185857 : Int) * 44105556298952087806159093760000 * 551319453736901097576988672 := rfl
  have hBridge57 : ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.lo)) = N3.frac (303251140000783728116227389185857) (44105556298952087806159093760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2115601422823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1016089795047 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (1016089795047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2194832506056393260509 : Int) * (1016089795047 : Int) * (352844450391616702449272750080000 : Int) = (2230146911241334014294621888898923 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (2230146911241334014294621888898923) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (834176742371 : Int) * (1102638907473802195153977344 : Int) = (612069402823265798536015625 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.hi) = N3.frac (612069402823265798536015625) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12167050013504024222388715520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2230146911241334014294621888898923 : Int) * 1102638907473802195153977344 + (612069402823265798536015625 : Int) * 352844450391616702449272750080000) * (12167050013504024222388715520000 : Int) = (83655486901544105856074030651687 : Int) * 352844450391616702449272750080000 * 1102638907473802195153977344 := rfl
  have hBridge77 : ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.hi)) = N3.frac (83655486901544105856074030651687) (12167050013504024222388715520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (44105556298952087806159093760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7559776648256 : Int) * 44105556298952087806159093760000 ≤ (303251140000783728116227389185857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31060136428192745829044985004032 rfl
  have hInt80 : (303251140000783728116227389185857 : Int) * 1099511627776 < ((7559776648256 : Int)+1) * 44105556298952087806159093760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13045419870759341977114108755967 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.lo))) = N3.frac (7559776648256) 1099511627776 := root129_rdn_cert (7559776648256 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12167050013504024222388715520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7559776648689 : Int)-1) * 12167050013504024222388715520000 < (83655486901544105856074030651687 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3869097939072386783078212698111 rfl
  have hInt84 : (83655486901544105856074030651687 : Int) * 1099511627776 ≤ (7559776648689 : Int) * 12167050013504024222388715520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8297952074431637439310502821888 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.hi))) = N3.frac (7559776648689) 1099511627776 := root129_rup_cert (7559776648689 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082F04.g.lo = N3.frac (118121510129) (17179869184) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7559776648256 : Int) * 17179869184 = (118121510129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.lo))) = q11EdgeS003G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082F04.g.hi = N3.frac (7559776648689) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7559776648689 : Int) * 1099511627776 = (7559776648689 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F04AtanValue.hi))) = q11EdgeS003G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082F04.l.lo = N3.frac (264450177845) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (264450177845 : Int) * 137438953472 = (264450177845 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.lo) = q11EdgeS003G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082F04.l.hi = N3.frac (2115601422823) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2115601422823 : Int) * 1099511627776 = (2115601422823 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F04LogValue.hi) = q11EdgeS003G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082F04.a.lo = N3.frac (417088371185) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417088371185 : Int) * 274877906944 = (417088371185 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G026082F04AtanValue.lo = q11EdgeS003G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082F04.a.hi = N3.frac (834176742371) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834176742371 : Int) * 549755813888 = (834176742371 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G026082F04AtanValue.hi = q11EdgeS003G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082F04_exact : edge (q11EdgeS003G026082X + frequencyEdge 4) q11EdgeS003G026082Y = q11EdgeS003G026082F04 := by
  rw [q11EdgeS003G026082F04U_exact]
  exact q11EdgeS003G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
