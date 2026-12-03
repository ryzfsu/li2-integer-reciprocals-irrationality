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
def q11EdgeS003G026082F03U : Rat := ((1873922347875237055509 : Rat) / 320910158181156205000)
def q11EdgeS003G026082F03LogArgument : Rat := ((3525367375403053856322785272582064347249081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082F03AtanArgument : Rat := ((1873922347875237055509 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082F03U_exact : q11EdgeS003G026082X + frequencyEdge 3 = q11EdgeS003G026082F03U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 2 + (7 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (1873922347875237055509 : Int) * 320910158181156205000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G026082X + frequencyEdge 3) = N3.frac (1873922347875237055509) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082F03U = N3.frac (1873922347875237055509) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1873922347875237055509 : Int) * 320910158181156205000 = (1873922347875237055509 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X + frequencyEdge 3) = q11EdgeS003G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082F03LogArgument_exact : q11EdgeS003G026082F03U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082F03LogArgument := by
  have hBridge1 : q11EdgeS003G026082F03U = N3.frac (1873922347875237055509) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1873922347875237055509 : Int) * (1873922347875237055509 : Int) * (102983329623854696771278350610002025000000 : Int) = (3511584965866240964247629022582064347249081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082F03U * q11EdgeS003G026082F03U) = N3.frac (3511584965866240964247629022582064347249081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03U ^ 2) = (q11EdgeS003G026082F03U * q11EdgeS003G026082F03U) := pow_two q11EdgeS003G026082F03U
  have hBridge8 : (q11EdgeS003G026082F03U ^ 2) = N3.frac (3511584965866240964247629022582064347249081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3511584965866240964247629022582064347249081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082F03U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082F03LogArgument = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 = (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082F03U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082F03AtanArgument_exact : q11EdgeS003G026082F03U / q11EdgeS003G026082Y = q11EdgeS003G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G026082F03U = N3.frac (1873922347875237055509) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1873922347875237055509 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (1873922347875237055509 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082F03U / q11EdgeS003G026082Y) = N3.frac (1873922347875237055509) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082F03AtanArgument = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1873922347875237055509 : Int) * 117398507387500000000 = (1873922347875237055509 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082F03U / q11EdgeS003G026082Y) = q11EdgeS003G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082F03LogK : Int := 5
def q11EdgeS003G026082F03LogDown : Rat := ((1176216588765 : Rat) / 1099511627776)
def q11EdgeS003G026082F03LogUp : Rat := ((588108294383 : Rat) / 549755813888)
def q11EdgeS003G026082F03LogY : Rat := ((76704960989 : Rat) / 2275728216541)
theorem q11EdgeS003G026082F03LogK_exact : logRed q11EdgeS003G026082F03LogArgument = q11EdgeS003G026082F03LogK := by
  have hBridge1 : q11EdgeS003G026082F03LogArgument = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42902334005243986710107264313902042554679 : Int) * 3525367375403053856322785272582064347249081 + (1468650209535446748822782210301092180448687 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082F03LogArgument.num = (3525367375403053856322785272582064347249081 : Int) ∧ q11EdgeS003G026082F03LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-42902334005243986710107264313902042554679) (1468650209535446748822782210301092180448687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3525367375403053856322785272582064347249081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3525367375403053856322785272582064347249081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3525367375403053856322785272582064347249081 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3525367375403053856322785272582064347249081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082F03LogArgument / pow2z (5 : Int)) = N3.frac (3525367375403053856322785272582064347249081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3295466547963350296680907219520064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295466547963350296680907219520064799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3525367375403053856322785272582064347249081 : Int) * 3 ≤ (4 : Int) * 3295466547963350296680907219520064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2605764065644239617755273060334066158252757 rfl
  have hBridge42 : (q11EdgeS003G026082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3295466547963350296680907219520064800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295466547963350296680907219520064799999999 rfl
  have hInt45 : (2 : Int) * 3295466547963350296680907219520064800000000 ≤ (3525367375403053856322785272582064347249081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3985169030282460975606541378706063441747243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3525367375403053856322785272582064347249081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G026082F03LogDown_exact : rdn (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK) = q11EdgeS003G026082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogArgument = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3295466547963350296680907219520064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3525367375403053856322785272582064347249081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK) = N3.frac (3525367375403053856322785272582064347249081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3295466547963350296680907219520064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1176216588765 : Int) * 3295466547963350296680907219520064800000000 ≤ (3525367375403053856322785272582064347249081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3194465444092273285473793458459986030073856 rfl
  have hInt18 : (3525367375403053856322785272582064347249081 : Int) * 1099511627776 < ((1176216588765 : Int)+1) * 3295466547963350296680907219520064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101001103871077011207113761060078769926143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK)) = N3.frac (1176216588765) 1099511627776 := root129_rdn_cert (1176216588765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F03LogDown = N3.frac (1176216588765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176216588765 : Int) * 1099511627776 = (1176216588765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK)) = q11EdgeS003G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F03LogUp_exact : rup (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK) = q11EdgeS003G026082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogArgument = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3295466547963350296680907219520064800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3525367375403053856322785272582064347249081 : Int) * 1 * (3295466547963350296680907219520064800000000 : Int) = (3525367375403053856322785272582064347249081 : Int) * 102983329623854696771278350610002025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK) = N3.frac (3525367375403053856322785272582064347249081) (3295466547963350296680907219520064800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3295466547963350296680907219520064800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1176216588766 : Int)-1) * 3295466547963350296680907219520064800000000 < (3525367375403053856322785272582064347249081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3194465444092273285473793458459986030073855 rfl
  have hInt18 : (3525367375403053856322785272582064347249081 : Int) * 1099511627776 ≤ (1176216588766 : Int) * 3295466547963350296680907219520064800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101001103871077011207113761060078769926144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK)) = N3.frac (1176216588766) 1099511627776 := root129_rup_cert (1176216588766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082F03LogUp = N3.frac (588108294383) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1176216588766 : Int) * 549755813888 = (588108294383 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082F03LogArgument / pow2z q11EdgeS003G026082F03LogK)) = q11EdgeS003G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082F03LogY_exact : logCoordinate q11EdgeS003G026082F03LogDown = q11EdgeS003G026082F03LogY := by
  have hBridge1 : q11EdgeS003G026082F03LogDown = N3.frac (1176216588765) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1176216588765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (76704960989 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082F03LogDown - (1 : Rat)) = N3.frac (76704960989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1176216588765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2275728216541 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082F03LogDown + (1 : Rat)) = N3.frac (2275728216541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76704960989 : Int) * 1099511627776 * (2275728216541 : Int) = (76704960989 : Int) * 1099511627776 * (2275728216541 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082F03LogDown - (1 : Rat)) / (q11EdgeS003G026082F03LogDown + (1 : Rat))) = N3.frac (76704960989) (2275728216541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082F03LogDown = ((q11EdgeS003G026082F03LogDown - (1 : Rat)) / (q11EdgeS003G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082F03LogDown = N3.frac (76704960989) (2275728216541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt23 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76704960989 : Int) * 2275728216541 = (76704960989 : Int) * 2275728216541 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082F03LogDown = q11EdgeS003G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082F03LogH0 : Rat := ((12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348 : Rat) / 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465)
def q11EdgeS003G026082F03LogH1 : Rat := ((831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123 : Rat) / 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265)
def q11EdgeS003G026082F03LogH2 : Rat := ((96340343523864222126982486612895414627496854913338309951019171043160315533408 : Rat) / 481310797860521058997159430981855445727886387263331016303623505333780092980065)
def q11EdgeS003G026082F03LogH3 : Rat := ((2657667874052052822626270144724884255401978224813599 : Rat) / 18587235945739860499972327282050274761511984660850373)
def q11EdgeS003G026082F03LogH4 : Rat := ((57021280930532602552774580 : Rat) / 512714952640527178014463419)
def q11EdgeS003G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F03LogP1 : Rat := ((5883651040324011858121 : Rat) / 5178938915560880586004681)
def q11EdgeS003G026082F03LogP2 : Rat := ((34617349564305827012116891875883023033650641 : Rat) / 26821408291110909812369880637879184360046153911761)
def q11EdgeS003G026082F03LogP3 : Rat := ((203676404777287957733456564274810287108638656517088426500372705561 : Rat) / 138906435168981546608126819908183389820457831822029153334379078018406953241)
def q11EdgeS003G026082F03LogP4 : Rat := ((1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881 : Rat) / 719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121)
def q11EdgeS003G026082F03LogP5 : Rat := ((7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601 : Rat) / 3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401)
def q11EdgeS003G026082F03LogP6 : Rat := ((41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721 : Rat) / 19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081)
theorem q11EdgeS003G026082F03LogH6_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 6 0 = q11EdgeS003G026082F03LogH6 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082F03LogH5_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 5 1 = q11EdgeS003G026082F03LogH5 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5178938915560880586004681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH6)) = q11EdgeS003G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 5 0 q11EdgeS003G026082F03LogH6 q11EdgeS003G026082F03LogH5 q11EdgeS003G026082F03LogH6_exact hBridge32
theorem q11EdgeS003G026082F03LogH4_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 4 2 = q11EdgeS003G026082F03LogH4 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH4 = N3.frac (57021280930532602552774580) (512714952640527178014463419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56968328071169686446051491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (1 : Int) * (56968328071169686446051491 : Int) = (5883651040324011858121 : Int) * 5178938915560880586004681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH5) = N3.frac (5883651040324011858121) (56968328071169686446051491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56968328071169686446051491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (512714952640527178014463419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56968328071169686446051491 + (5883651040324011858121 : Int) * 9) * (512714952640527178014463419 : Int) = (57021280930532602552774580 : Int) * 9 * 56968328071169686446051491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH5)) = N3.frac (57021280930532602552774580) (512714952640527178014463419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (512714952640527178014463419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (512714952640527178014463419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57021280930532602552774580 : Int) * 512714952640527178014463419 = (57021280930532602552774580 : Int) * 512714952640527178014463419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH5)) = q11EdgeS003G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 4 1 q11EdgeS003G026082F03LogH5 q11EdgeS003G026082F03LogH4 q11EdgeS003G026082F03LogH5_exact hBridge32
theorem q11EdgeS003G026082F03LogH3_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 3 3 = q11EdgeS003G026082F03LogH3 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH3 = N3.frac (2657667874052052822626270144724884255401978224813599) (18587235945739860499972327282050274761511984660850373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH4 = N3.frac (57021280930532602552774580) (512714952640527178014463419) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (512714952640527178014463419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2655319420819980071424618183150039251644569237264339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (57021280930532602552774580 : Int) * (2655319420819980071424618183150039251644569237264339 : Int) = (335493318867535885950280224977857679629855364180 : Int) * 5178938915560880586004681 * 512714952640527178014463419 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH4) = N3.frac (335493318867535885950280224977857679629855364180) (2655319420819980071424618183150039251644569237264339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2655319420819980071424618183150039251644569237264339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18587235945739860499972327282050274761511984660850373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2655319420819980071424618183150039251644569237264339 + (335493318867535885950280224977857679629855364180 : Int) * 7) * (18587235945739860499972327282050274761511984660850373 : Int) = (2657667874052052822626270144724884255401978224813599 : Int) * 7 * 2655319420819980071424618183150039251644569237264339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH4)) = N3.frac (2657667874052052822626270144724884255401978224813599) (18587235945739860499972327282050274761511984660850373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18587235945739860499972327282050274761511984660850373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18587235945739860499972327282050274761511984660850373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2657667874052052822626270144724884255401978224813599 : Int) * 18587235945739860499972327282050274761511984660850373 = (2657667874052052822626270144724884255401978224813599 : Int) * 18587235945739860499972327282050274761511984660850373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH4)) = q11EdgeS003G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 3 2 q11EdgeS003G026082F03LogH4 q11EdgeS003G026082F03LogH3 q11EdgeS003G026082F03LogH4_exact hBridge32
theorem q11EdgeS003G026082F03LogH2_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 2 4 = q11EdgeS003G026082F03LogH2 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH2 = N3.frac (96340343523864222126982486612895414627496854913338309951019171043160315533408) (481310797860521058997159430981855445727886387263331016303623505333780092980065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH3 = N3.frac (2657667874052052822626270144724884255401978224813599) (18587235945739860499972327282050274761511984660850373) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18587235945739860499972327282050274761511984660850373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96262159572104211799431886196371089145577277452666203260724701066756018596013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (2657667874052052822626270144724884255401978224813599 : Int) * (96262159572104211799431886196371089145577277452666203260724701066756018596013 : Int) = (15636790352002065510120083304865096383915492134421338058893995280859387479 : Int) * 5178938915560880586004681 * 18587235945739860499972327282050274761511984660850373 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH3) = N3.frac (15636790352002065510120083304865096383915492134421338058893995280859387479) (96262159572104211799431886196371089145577277452666203260724701066756018596013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96262159572104211799431886196371089145577277452666203260724701066756018596013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (481310797860521058997159430981855445727886387263331016303623505333780092980065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96262159572104211799431886196371089145577277452666203260724701066756018596013 + (15636790352002065510120083304865096383915492134421338058893995280859387479 : Int) * 5) * (481310797860521058997159430981855445727886387263331016303623505333780092980065 : Int) = (96340343523864222126982486612895414627496854913338309951019171043160315533408 : Int) * 5 * 96262159572104211799431886196371089145577277452666203260724701066756018596013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH3)) = N3.frac (96340343523864222126982486612895414627496854913338309951019171043160315533408) (481310797860521058997159430981855445727886387263331016303623505333780092980065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481310797860521058997159430981855445727886387263331016303623505333780092980065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481310797860521058997159430981855445727886387263331016303623505333780092980065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96340343523864222126982486612895414627496854913338309951019171043160315533408 : Int) * 481310797860521058997159430981855445727886387263331016303623505333780092980065 = (96340343523864222126982486612895414627496854913338309951019171043160315533408 : Int) * 481310797860521058997159430981855445727886387263331016303623505333780092980065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH3)) = q11EdgeS003G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 2 3 q11EdgeS003G026082F03LogH3 q11EdgeS003G026082F03LogH2 q11EdgeS003G026082F03LogH3_exact hBridge32
theorem q11EdgeS003G026082F03LogH1_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 1 5 = q11EdgeS003G026082F03LogH1 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH1 = N3.frac (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123) (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH2 = N3.frac (96340343523864222126982486612895414627496854913338309951019171043160315533408) (481310797860521058997159430981855445727886387263331016303623505333780092980065) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (481310797860521058997159430981855445727886387263331016303623505333780092980065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (96340343523864222126982486612895414627496854913338309951019171043160315533408 : Int) * (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) = (566832962399356409053394214939224061982572333940888036234710589002351621482251625668388185331606368 : Int) * 5178938915560880586004681 * 481310797860521058997159430981855445727886387263331016303623505333780092980065 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH2) = N3.frac (566832962399356409053394214939224061982572333940888036234710589002351621482251625668388185331606368) (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 + (566832962399356409053394214939224061982572333940888036234710589002351621482251625668388185331606368 : Int) * 3) * (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) = (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123 : Int) * 3 * 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH2)) = N3.frac (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123) (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123 : Int) * 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 = (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123 : Int) * 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH2)) = q11EdgeS003G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 1 4 q11EdgeS003G026082F03LogH2 q11EdgeS003G026082F03LogH1 q11EdgeS003G026082F03LogH2_exact hBridge32
theorem q11EdgeS003G026082F03LogH0_exact : hsum (q11EdgeS003G026082F03LogY ^ 2) 0 6 = q11EdgeS003G026082F03LogH0 := by
  have hBridge1 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt2 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge6 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge8 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082F03LogH0 = N3.frac (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348) (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082F03LogH1 = N3.frac (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123) (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265) := rfl
  have hInt19 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5883651040324011858121 : Int) * (831459906802235735399649882632152650677488123254074065247057210654654133511175222793580310896441501123 : Int) * (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) = (4892019945644680228265420735488450335601843047655609414548337621271810071224730755847229599385135479345296991905641738169883 : Int) * 5178938915560880586004681 * 2492679221519509136971789465251640279846516652760399531632467500196955345669078913503735768133329684265 := rfl
  have hBridge23 : ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH1) = N3.frac (4892019945644680228265420735488450335601843047655609414548337621271810071224730755847229599385135479345296991905641738169883) (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 + (4892019945644680228265420735488450335601843047655609414548337621271810071224730755847229599385135479345296991905641738169883 : Int) * 1) * (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) = (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348 : Int) * 1 * 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH1)) = N3.frac (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348) (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348 : Int) * 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 = (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348 : Int) * 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082F03LogY ^ 2) * q11EdgeS003G026082F03LogH1)) = q11EdgeS003G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 0 5 q11EdgeS003G026082F03LogH1 q11EdgeS003G026082F03LogH0 q11EdgeS003G026082F03LogH1_exact hBridge32
theorem q11EdgeS003G026082F03LogP0_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F03LogP0 := by
  have hBridge1 : q11EdgeS003G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082F03LogP1_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F03LogP1 := by
  have hBridge1 : q11EdgeS003G026082F03LogP1 = N3.frac (5883651040324011858121) (5178938915560880586004681) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5883651040324011858121 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 1 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP0 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5883651040324011858121 : Int) * 5178938915560880586004681 = (5883651040324011858121 : Int) * 5178938915560880586004681 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP0 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 0 q11EdgeS003G026082F03LogP0 q11EdgeS003G026082F03LogP1 q11EdgeS003G026082F03LogP0_exact hBridge19
theorem q11EdgeS003G026082F03LogP2_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F03LogP2 := by
  have hBridge1 : q11EdgeS003G026082F03LogP2 = N3.frac (34617349564305827012116891875883023033650641) (26821408291110909812369880637879184360046153911761) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP1 = N3.frac (5883651040324011858121) (5178938915560880586004681) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26821408291110909812369880637879184360046153911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5883651040324011858121 : Int) * (5883651040324011858121 : Int) * (26821408291110909812369880637879184360046153911761 : Int) = (34617349564305827012116891875883023033650641 : Int) * 5178938915560880586004681 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP1 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (34617349564305827012116891875883023033650641) (26821408291110909812369880637879184360046153911761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26821408291110909812369880637879184360046153911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26821408291110909812369880637879184360046153911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34617349564305827012116891875883023033650641 : Int) * 26821408291110909812369880637879184360046153911761 = (34617349564305827012116891875883023033650641 : Int) * 26821408291110909812369880637879184360046153911761 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP1 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 1 q11EdgeS003G026082F03LogP1 q11EdgeS003G026082F03LogP2 q11EdgeS003G026082F03LogP1_exact hBridge19
theorem q11EdgeS003G026082F03LogP3_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F03LogP3 := by
  have hBridge1 : q11EdgeS003G026082F03LogP3 = N3.frac (203676404777287957733456564274810287108638656517088426500372705561) (138906435168981546608126819908183389820457831822029153334379078018406953241) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP2 = N3.frac (34617349564305827012116891875883023033650641) (26821408291110909812369880637879184360046153911761) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (26821408291110909812369880637879184360046153911761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138906435168981546608126819908183389820457831822029153334379078018406953241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34617349564305827012116891875883023033650641 : Int) * (5883651040324011858121 : Int) * (138906435168981546608126819908183389820457831822029153334379078018406953241 : Int) = (203676404777287957733456564274810287108638656517088426500372705561 : Int) * 26821408291110909812369880637879184360046153911761 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP2 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (203676404777287957733456564274810287108638656517088426500372705561) (138906435168981546608126819908183389820457831822029153334379078018406953241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138906435168981546608126819908183389820457831822029153334379078018406953241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138906435168981546608126819908183389820457831822029153334379078018406953241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (203676404777287957733456564274810287108638656517088426500372705561 : Int) * 138906435168981546608126819908183389820457831822029153334379078018406953241 = (203676404777287957733456564274810287108638656517088426500372705561 : Int) * 138906435168981546608126819908183389820457831822029153334379078018406953241 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP2 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 2 q11EdgeS003G026082F03LogP2 q11EdgeS003G026082F03LogP3 q11EdgeS003G026082F03LogP2_exact hBridge19
theorem q11EdgeS003G026082F03LogP4_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F03LogP4 := by
  have hBridge1 : q11EdgeS003G026082F03LogP4 = N3.frac (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881) (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP3 = N3.frac (203676404777287957733456564274810287108638656517088426500372705561) (138906435168981546608126819908183389820457831822029153334379078018406953241) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (138906435168981546608126819908183389820457831822029153334379078018406953241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (203676404777287957733456564274810287108638656517088426500372705561 : Int) * (5883651040324011858121 : Int) * (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 : Int) = (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881 : Int) * 138906435168981546608126819908183389820457831822029153334379078018406953241 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP3 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881) (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881 : Int) * 719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 = (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881 : Int) * 719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP3 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 3 q11EdgeS003G026082F03LogP3 q11EdgeS003G026082F03LogP4 q11EdgeS003G026082F03LogP3_exact hBridge19
theorem q11EdgeS003G026082F03LogP5_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F03LogP5 := by
  have hBridge1 : q11EdgeS003G026082F03LogP5 = N3.frac (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601) (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP4 = N3.frac (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881) (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1198360890857344831265221749554608964588166372401805602039752336720841331067851639710881 : Int) * (5883651040324011858121 : Int) * (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 : Int) = (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601 : Int) * 719387942718473055403113842785466170229874935861587166416296536853378166138262312699490842174121121 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP4 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601) (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601 : Int) * 3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 = (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601 : Int) * 3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP4 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 4 q11EdgeS003G026082F03LogP4 q11EdgeS003G026082F03LogP5 q11EdgeS003G026082F03LogP4_exact hBridge19
theorem q11EdgeS003G026082F03LogP6_exact : (q11EdgeS003G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F03LogP6 := by
  have hBridge1 : q11EdgeS003G026082F03LogP6 = N3.frac (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721) (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081) := rfl
  have hBridge2 : q11EdgeS003G026082F03LogP5 = N3.frac (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601) (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401) := rfl
  have hBridge3 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hInt4 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge8 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge10 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge9.trans hBridge8
  have hInt11 : (3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7050737302176426547058471642116274285730779603450686504169212044022335509539921070296339829876519184031914601 : Int) * (5883651040324011858121 : Int) * (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 : Int) = (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721 : Int) * 3725666211929981726882776347876416876158079914656489605693544694254111844890869987709536409385977950816324600013673966967401 * 5178938915560880586004681 := rfl
  have hBridge15 : (q11EdgeS003G026082F03LogP5 * (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721) (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721 : Int) * 19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 = (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721 : Int) * 19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 := rfl
  have hBridge19 : (q11EdgeS003G026082F03LogP5 * (q11EdgeS003G026082F03LogY ^ 2)) = q11EdgeS003G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03LogY ^ 2) 5 q11EdgeS003G026082F03LogP5 q11EdgeS003G026082F03LogP6 q11EdgeS003G026082F03LogP5_exact hBridge19
def q11EdgeS003G026082F03LogPositive : QI := ⟨((1942382289903 : Rat) / 549755813888), ((121398893119 : Rat) / 34359738368)⟩
theorem q11EdgeS003G026082F03LogPositive_exact : logPos q11EdgeS003G026082F03LogArgument q11EdgeS003G026082F03LogK = q11EdgeS003G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082F03LogArgument q11EdgeS003G026082F03LogK q11EdgeS003G026082F03LogDown q11EdgeS003G026082F03LogUp q11EdgeS003G026082F03LogY q11EdgeS003G026082F03LogH0 q11EdgeS003G026082F03LogP6 q11EdgeS003G026082F03LogPositive
    q11EdgeS003G026082F03LogDown_exact q11EdgeS003G026082F03LogUp_exact q11EdgeS003G026082F03LogY_exact q11EdgeS003G026082F03LogH0_exact q11EdgeS003G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03LogDown = N3.frac (1176216588765) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082F03LogUp = N3.frac (588108294383) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082F03LogY = N3.frac (76704960989) (2275728216541) := rfl
  have hBridge7 : q11EdgeS003G026082F03LogH0 = N3.frac (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348) (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465) := rfl
  have hBridge8 : q11EdgeS003G026082F03LogP6 = N3.frac (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721) (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1176216588765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1176216588764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2275728216541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2275728216540 rfl
  have hInt15 : (0 : Int) * 2275728216541 ≤ (76704960989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76704960989 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76704960989 : Int) * (12914325444283031363877085466127272926223348747332392093142680703211769352618089238169390888121798735057910036039285937280214348 : Int) * (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) = (990592829402980013840855304470311350714917840765073153320561377750741855198236320029503857847274635453126535970265011890495142324898070172 : Int) * 2275728216541 * 12909433424337386683648820045391784475887746904284736483728132365590497542546864507413543658522413599578564739047380295542044465 := rfl
  have hBridge21 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0) = N3.frac (990592829402980013840855304470311350714917840765073153320561377750741855198236320029503857847274635453126535970265011890495142324898070172) (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (990592829402980013840855304470311350714917840765073153320561377750741855198236320029503857847274635453126535970265011890495142324898070172 : Int) * (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) = (1981185658805960027681710608940622701429835681530146306641122755501483710396472640059007715694549270906253071940530023780990284649796140344 : Int) * 1 * 29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) = N3.frac (1981185658805960027681710608940622701429835681530146306641122755501483710396472640059007715694549270906253071940530023780990284649796140344) (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (43910170775337956943428045381813838471824519044482394615460253180983804457301393300163154603620887879198449351271456674357469913732156927683705673068744228103821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76704960989 : Int) * (41484077863001648811485416240824212445761638725906741214645133256401464311717615906039082096060801297092877746170718442435200324721 : Int) * (43910170775337956943428045381813838471824519044482394615460253180983804457301393300163154603620887879198449351271456674357469913732156927683705673068744228103821 : Int) = (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 2275728216541 * 19294997731354473468797240256740100766465218590858615674783962032189208044642459074740225589480684206311831041451900722459553853368199523616360404081 := rfl
  have hBridge31 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) = N3.frac (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069) (43910170775337956943428045381813838471824519044482394615460253180983804457301393300163154603620887879198449351271456674357469913732156927683705673068744228103821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2275728216541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (76704960989 : Int) * (76704960989 : Int) * (5178938915560880586004681 : Int) = (5883651040324011858121 : Int) * 2275728216541 * 2275728216541 := rfl
  have hBridge36 : (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) = N3.frac (5883651040324011858121) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082F03LogY ^ 2) = (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogY) := pow_two q11EdgeS003G026082F03LogY
  have hBridge38 : (q11EdgeS003G026082F03LogY ^ 2) = N3.frac (5883651040324011858121) (5178938915560880586004681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5178938915560880586004681 - (5883651040324011858121 : Int) * 1) * (5178938915560880586004681 : Int) = (5173055264520556574146560 : Int) * 1 * 5178938915560880586004681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2)) = N3.frac (5173055264520556574146560) (5178938915560880586004681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (43910170775337956943428045381813838471824519044482394615460253180983804457301393300163154603620887879198449351271456674357469913732156927683705673068744228103821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5178938915560880586004681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (43860285629717323072129261516691788554777714674013963144403946663108236978288664433453284494327819207033487111039153072545430732277580297420390678699464154152960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5173055264520556574146560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 5178938915560880586004681 * (43860285629717323072129261516691788554777714674013963144403946663108236978288664433453284494327819207033487111039153072545430732277580297420390678699464154152960 : Int) = (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 43910170775337956943428045381813838471824519044482394615460253180983804457301393300163154603620887879198449351271456674357469913732156927683705673068744228103821 * (5173055264520556574146560 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))) = N3.frac (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069) (43860285629717323072129261516691788554777714674013963144403946663108236978288664433453284494327819207033487111039153072545430732277580297420390678699464154152960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (43860285629717323072129261516691788554777714674013963144403946663108236978288664433453284494327819207033487111039153072545430732277580297420390678699464154152960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * (21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 : Int) = (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 1 * 43860285629717323072129261516691788554777714674013963144403946663108236978288664433453284494327819207033487111039153072545430732277580297420390678699464154152960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2)))) = N3.frac (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069) (21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G026082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G026082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G026082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((588108294383 : Int) * 1099511627776 - (1176216588765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1176216588765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1176216588765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1176216588765 : Int) = (1 : Int) * 1099511627776 * (1176216588765 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) / q11EdgeS003G026082F03LogDown) = N3.frac (1) (1176216588765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1981185658805960027681710608940622701429835681530146306641122755501483710396472640059007715694549270906253071940530023780990284649796140344 : Int) * 21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 - (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565) * (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) = (113875365580875540811303169291304939501993276091250337958560168690475213971572538523258036044768097814175605110795941104956867166037186642821655954311862147032983 : Int) * 29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 * 21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) = N3.frac (113875365580875540811303169291304939501993276091250337958560168690475213971572538523258036044768097814175605110795941104956867166037186642821655954311862147032983) (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((113875365580875540811303169291304939501993276091250337958560168690475213971572538523258036044768097814175605110795941104956867166037186642821655954311862147032983 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960) * (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Int) = (113796039203995166018401003813135587284416022242200234607109273720369828157782096890289506776053520774111477878777330017035451109858961132186902445406454591852506178348546586107 : Int) * 1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogK : Rat) * L2.lo)) = N3.frac (113796039203995166018401003813135587284416022242200234607109273720369828157782096890289506776053520774111477878777330017035451109858961132186902445406454591852506178348546586107) (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1981185658805960027681710608940622701429835681530146306641122755501483710396472640059007715694549270906253071940530023780990284649796140344 : Int) * 21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 + (3182034574146179958527667067894848244858794776863388248521473421910980854552775463656813681687712114065589786629771202261094883068124437309069 : Int) * 29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565) * (187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440 : Int) = (12652818397875060144592943745535183679472667171895218629646062703048556027097716166394343071766168801924990232300400741228632700780216865670029771867002832514401 : Int) * 29378361903322095462248811808258496350925472680202697189362778135054042368837019232367796182758052616243691242804803823272082343215370495565 * 21930142814858661536064630758345894277388857337006981572201973331554118489144332216726642247163909603516743555519576536272715366138790148710195339349732077076480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) = N3.frac (12652818397875060144592943745535183679472667171895218629646062703048556027097716166394343071766168801924990232300400741228632700780216865670029771867002832514401) (187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1176216588765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((12652818397875060144592943745535183679472667171895218629646062703048556027097716166394343071766168801924990232300400741228632700780216865670029771867002832514401 : Int) * 1176216588765 + (1 : Int) * 187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440) * (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) = (113875365582311179102123787164204406636534901850283110893066648108605977057188726017135259289994565153663850118137293622927341698113428923818083072283985356576873 : Int) * 187624555193790770919664063154737095484326890549948620117727994058851902629345953409772383670180115496754361530556377032555453688076315716742782347769929992765440 * 1176216588765 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) / q11EdgeS003G026082F03LogDown)) = N3.frac (113875365582311179102123787164204406636534901850283110893066648108605977057188726017135259289994565153663850118137293622927341698113428923818083072283985356576873) (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((113875365582311179102123787164204406636534901850283110893066648108605977057188726017135259289994565153663850118137293622927341698113428923818083072283985356576873 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960) * (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Int) = (113796039204022548645874143058295118912565560446412345932016599264591295194809721921313019785383260063260342668215567354440167998304839718907586926720838240091590712147711298053 : Int) * 1688620996744116938276976568392633859358942014949537581059551946529667123664113580687951453031621039470789253775007393292999083192686841450685041129929369934888960 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) / q11EdgeS003G026082F03LogDown)) + ((q11EdgeS003G026082F03LogK : Rat) * L2.hi)) = N3.frac (113796039204022548645874143058295118912565560446412345932016599264591295194809721921313019785383260063260342668215567354440167998304839718907586926720838240091590712147711298053) (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3884764579806 : Int) * 32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 ≤ (113796039203995166018401003813135587284416022242200234607109273720369828157782096890289506776053520774111477878777330017035451109858961132186902445406454591852506178348546586107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4658937287109643093360765147234727882075451310067435638651755497863390886556106196172964427992357765656025470119373204639431005386715420959100949158500465907424374275316908032 rfl
  have hInt114 : (113796039203995166018401003813135587284416022242200234607109273720369828157782096890289506776053520774111477878777330017035451109858961132186902445406454591852506178348546586107 : Int) * 1099511627776 < ((3884764579806 : Int)+1) * 32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27548952207674081467891381924463153041366283289037208775478492505708446036358657839775816643319994213996174347061401356155381830167156524435129724248660673292575625724683091967 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogK : Rat) * L2.lo))) = N3.frac (3884764579806) 1099511627776 := root129_rdn_cert (3884764579806 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3884764579808 : Int)-1) * 32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 < (113796039204022548645874143058295118912565560446412345932016599264591295194809721921313019785383260063260342668215567354440167998304839718907586926720838240091590712147711298053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558565098101067694173167343991140614592139133540312698211800019263216503666630378278103894449464003771653119018995959410389933555015374445091353264571108293106275159929520127 rfl
  have hInt118 : (113796039204022548645874143058295118912565560446412345932016599264591295194809721921313019785383260063260342668215567354440167998304839718907586926720838240091590712147711298053 : Int) * 1099511627776 ≤ (3884764579808 : Int) * 32207889494783724561252147071697880923441734599104644414130248003571836922914764035948781071312351979652199817180774560794812835553871945394230673407161139200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29649324396682656867078979727706740308849595465564331715918447984308620419248133657670677176862887975880546698161778601384422901998856570949139320142590030906893724840070479872 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) / q11EdgeS003G026082F03LogDown)) + ((q11EdgeS003G026082F03LogK : Rat) * L2.hi))) = N3.frac (3884764579808) 1099511627776 := root129_rup_cert (3884764579808 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082F03LogPositive.lo = N3.frac (1942382289903) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G026082F03LogPositive.hi = N3.frac (121398893119) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3884764579806 : Int) * 549755813888 = (1942382289903 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogK : Rat) * L2.lo))) = q11EdgeS003G026082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3884764579808 : Int) * 34359738368 = (121398893119 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082F03LogY * q11EdgeS003G026082F03LogP6) / ((1 : Rat) - (q11EdgeS003G026082F03LogY ^ 2))))) + ((q11EdgeS003G026082F03LogUp - q11EdgeS003G026082F03LogDown) / q11EdgeS003G026082F03LogDown)) + ((q11EdgeS003G026082F03LogK : Rat) * L2.hi))) = q11EdgeS003G026082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082F03LogValue : QI := ⟨((1942382289903 : Rat) / 549755813888), ((121398893119 : Rat) / 34359738368)⟩
theorem q11EdgeS003G026082F03LogValue_exact : logI q11EdgeS003G026082F03LogArgument = q11EdgeS003G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082F03LogArgument q11EdgeS003G026082F03LogK q11EdgeS003G026082F03LogPositive q11EdgeS003G026082F03LogValue q11EdgeS003G026082F03LogK_exact q11EdgeS003G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03LogArgument = N3.frac (3525367375403053856322785272582064347249081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (3525367375403053856322785272582064347249081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3525367375403053856322785272582064347249080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F03LogPositive.lo = N3.frac (1942382289903) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082F03LogPositive.hi = N3.frac (121398893119) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G026082F03LogValue.lo = N3.frac (1942382289903) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082F03LogValue.hi = N3.frac (121398893119) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1942382289903 : Int) * 549755813888 = (1942382289903 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082F03LogPositive.lo = q11EdgeS003G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (121398893119 : Int) * 34359738368 = (121398893119 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G026082F03LogPositive.hi = q11EdgeS003G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082F03AtanMagnitude : Rat := ((1873922347875237055509 : Rat) / 117398507387500000000)
def q11EdgeS003G026082F03AtanReduced : Rat := ((117398507387500000000 : Rat) / 1873922347875237055509)
def q11EdgeS003G026082F03AtanRatio : Rat := ((117398507387500000000 : Rat) / 1873922347875237055509)
def q11EdgeS003G026082F03AtanDown : Rat := ((8610350377 : Rat) / 137438953472)
def q11EdgeS003G026082F03AtanUp : Rat := ((68882803017 : Rat) / 1099511627776)
def q11EdgeS003G026082F03AtanIndex : Nat := 0
theorem q11EdgeS003G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082F03AtanArgument = q11EdgeS003G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082F03AtanArgument = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (1873922347875237055509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873922347875237055509 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082F03AtanMagnitude = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1873922347875237055509 : Int) * 117398507387500000000 = (1873922347875237055509 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082F03AtanArgument = q11EdgeS003G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082F03AtanMagnitude = q11EdgeS003G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G026082F03AtanMagnitude = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (1873922347875237055509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756523840487737055508 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (1873922347875237055509 : Int) = (117398507387500000000 : Int) * 1 * (1873922347875237055509 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082F03AtanMagnitude) = N3.frac (117398507387500000000) (1873922347875237055509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082F03AtanReduced = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hInt14 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 1873922347875237055509 = (117398507387500000000 : Int) * 1873922347875237055509 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082F03AtanMagnitude) = q11EdgeS003G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082F03AtanIndex_exact : atIdx q11EdgeS003G026082F03AtanReduced = q11EdgeS003G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G026082F03AtanReduced = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1873922347875237055509 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1873922347875237055508 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (117398507387500000000 : Int) * 8 < (1 : Int) * 1873922347875237055509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 934734288775237055508 rfl
  have hBridge13 : q11EdgeS003G026082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G026082F03AtanIndex]
theorem q11EdgeS003G026082F03AtanRatio_exact : (q11EdgeS003G026082F03AtanReduced - (q11EdgeS003G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082F03AtanReduced * ((q11EdgeS003G026082F03AtanIndex : Rat) / 4)) = q11EdgeS003G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G026082F03AtanReduced = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G026082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G026082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G026082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 1 - (0 : Int) * 1873922347875237055509) * (1873922347875237055509 : Int) = (117398507387500000000 : Int) * 1873922347875237055509 * 1 := rfl
  have hBridge16 : (q11EdgeS003G026082F03AtanReduced - ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (117398507387500000000) (1873922347875237055509) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1873922347875237055509 * 1 := rfl
  have hBridge22 : (q11EdgeS003G026082F03AtanReduced * ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082F03AtanReduced * ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (117398507387500000000 : Int) * 1 * (1873922347875237055509 : Int) = (117398507387500000000 : Int) * 1873922347875237055509 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F03AtanReduced - ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F03AtanReduced * ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (117398507387500000000) (1873922347875237055509) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082F03AtanRatio = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hInt35 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1873922347875237055509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (117398507387500000000 : Int) * 1873922347875237055509 = (117398507387500000000 : Int) * 1873922347875237055509 := rfl
  have hBridge38 : ((q11EdgeS003G026082F03AtanReduced - ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082F03AtanReduced * ((q11EdgeS003G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082F03AtanDown_exact : rdn q11EdgeS003G026082F03AtanRatio = q11EdgeS003G026082F03AtanDown := by
  have hBridge1 : q11EdgeS003G026082F03AtanRatio = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hInt2 : 0 < (1873922347875237055509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68882803016 : Int) * 1873922347875237055509 ≤ (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132705956269695384856 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 < ((68882803016 : Int)+1) * 1873922347875237055509 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1741216391605541670652 rfl
  have hBridge5 : (rdn q11EdgeS003G026082F03AtanRatio) = N3.frac (68882803016) 1099511627776 := root129_rdn_cert (68882803016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68882803016 : Int) * 137438953472 = (8610350377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082F03AtanRatio) = q11EdgeS003G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082F03AtanUp_exact : rup q11EdgeS003G026082F03AtanRatio = q11EdgeS003G026082F03AtanUp := by
  have hBridge1 : q11EdgeS003G026082F03AtanRatio = N3.frac (117398507387500000000) (1873922347875237055509) := rfl
  have hInt2 : 0 < (1873922347875237055509 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68882803017 : Int)-1) * 1873922347875237055509 < (117398507387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132705956269695384855 rfl
  have hInt4 : (117398507387500000000 : Int) * 1099511627776 ≤ (68882803017 : Int) * 1873922347875237055509 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1741216391605541670653 rfl
  have hBridge5 : (rup q11EdgeS003G026082F03AtanRatio) = N3.frac (68882803017) 1099511627776 := root129_rup_cert (68882803017 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082F03AtanUp = N3.frac (68882803017) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68882803017 : Int) * 1099511627776 = (68882803017 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082F03AtanRatio) = q11EdgeS003G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082F03AtanH0 : Rat := ((8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G026082F03AtanH1 : Rat := ((146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G026082F03AtanH2 : Rat := ((4657756186274852378131228555408854148760247841877300460943515424070197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G026082F03AtanH3 : Rat := ((35216893580948773332750600138978094393030669855 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G026082F03AtanH4 : Rat := ((207116882043732053023463 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082F03AtanP1 : Rat := ((74138133614704042129 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G026082F03AtanP2 : Rat := ((5496462855871709439855869723731406852641 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G026082F03AtanP3 : Rat := ((407497497616874560305636904945081831862736168279272558912689 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G026082F03AtanP4 : Rat := ((30211103925977388138801166327951413680061922592502958247073264960976213488674881 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G026082F03AtanP5 : Rat := ((2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G026082F03AtanP6 : Rat := ((166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G026082F03AtanH6_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 6 0 = q11EdgeS003G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082F03AtanH5_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 5 1 = q11EdgeS003G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-74138133614704042129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH6)) = q11EdgeS003G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 5 0 q11EdgeS003G026082F03AtanH6 q11EdgeS003G026082F03AtanH5 q11EdgeS003G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_85507fdaedb1ba10 : q11EdgeS003G026082F03AtanH4 = N3.frac (207116882043732053023463) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanH4_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 4 2 = q11EdgeS003G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH4 = N3.frac (207116882043732053023463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_85507fdaedb1ba10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74138133614704042129 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-74138133614704042129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH5) = N3.frac (-74138133614704042129) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-74138133614704042129 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207116882043732053023463 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH5)) = N3.frac (207116882043732053023463) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207116882043732053023463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207116882043732053023463 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH5)) = q11EdgeS003G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 4 1 q11EdgeS003G026082F03AtanH5 q11EdgeS003G026082F03AtanH4 q11EdgeS003G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b27fcca5c2437ba0 : q11EdgeS003G026082F03AtanH3 = N3.frac (35216893580948773332750600138978094393030669855) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanH3_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 3 3 = q11EdgeS003G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH3 = N3.frac (35216893580948773332750600138978094393030669855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b27fcca5c2437ba0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH4 = N3.frac (207116882043732053023463) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_85507fdaedb1ba10
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-74138133614704042129 : Int) * (207116882043732053023463 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-15355259074819103348853943556701461777472727 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH4) = N3.frac (-15355259074819103348853943556701461777472727) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-15355259074819103348853943556701461777472727 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35216893580948773332750600138978094393030669855 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH4)) = N3.frac (35216893580948773332750600138978094393030669855) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35216893580948773332750600138978094393030669855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35216893580948773332750600138978094393030669855 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH4)) = q11EdgeS003G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 3 2 q11EdgeS003G026082F03AtanH4 q11EdgeS003G026082F03AtanH3 q11EdgeS003G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2124defcdbc116e3 : q11EdgeS003G026082F03AtanH2 = N3.frac (4657756186274852378131228555408854148760247841877300460943515424070197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanH2_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 2 4 = q11EdgeS003G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH2 = N3.frac (4657756186274852378131228555408854148760247841877300460943515424070197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2124defcdbc116e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH3 = N3.frac (35216893580948773332750600138978094393030669855) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b27fcca5c2437ba0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-74138133614704042129 : Int) * (35216893580948773332750600138978094393030669855 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2610914761799193258966361683459373089477485865570744281537010321295 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH3) = N3.frac (-2610914761799193258966361683459373089477485865570744281537010321295) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2610914761799193258966361683459373089477485865570744281537010321295 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4657756186274852378131228555408854148760247841877300460943515424070197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH3)) = N3.frac (4657756186274852378131228555408854148760247841877300460943515424070197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4657756186274852378131228555408854148760247841877300460943515424070197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4657756186274852378131228555408854148760247841877300460943515424070197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH3)) = q11EdgeS003G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 2 3 q11EdgeS003G026082F03AtanH3 q11EdgeS003G026082F03AtanH2 q11EdgeS003G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20e3f8f4f0db7b26 : q11EdgeS003G026082F03AtanH1 = N3.frac (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanH1_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 1 5 = q11EdgeS003G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH1 = N3.frac (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_20e3f8f4f0db7b26
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH2 = N3.frac (4657756186274852378131228555408854148760247841877300460943515424070197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2124defcdbc116e3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74138133614704042129 : Int) * (4657756186274852378131228555408854148760247841877300460943515424070197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-345317350482759335119766541914334054472961131093198093768217084989881490849208677341329413 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH2) = N3.frac (-345317350482759335119766541914334054472961131093198093768217084989881490849208677341329413) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-345317350482759335119766541914334054472961131093198093768217084989881490849208677341329413 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH2)) = N3.frac (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH2)) = q11EdgeS003G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 1 4 q11EdgeS003G026082F03AtanH2 q11EdgeS003G026082F03AtanH1 q11EdgeS003G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86e827a1a4adaac1 : q11EdgeS003G026082F03AtanH0 = N3.frac (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanH0_exact : hsum (-q11EdgeS003G026082F03AtanDown ^ 2) 0 6 = q11EdgeS003G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge8 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (-74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082F03AtanH0 = N3.frac (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_86e827a1a4adaac1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082F03AtanH1 = N3.frac (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_20e3f8f4f0db7b26
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-74138133614704042129 : Int) * (146703217191162955017383656590137651946429913536666574999028171602779518585816659800272668667 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-10876302717825386184488276991815886896252173492947279335721343161462442449564070084162551093635849956966826272043 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH1) = N3.frac (-10876302717825386184488276991815886896252173492947279335721343161462442449564070084162551093635849956966826272043) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-10876302717825386184488276991815886896252173492947279335721343161462442449564070084162551093635849956966826272043 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH1)) = N3.frac (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082F03AtanDown ^ 2)) * q11EdgeS003G026082F03AtanH1)) = q11EdgeS003G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082F03AtanDown ^ 2) 0 5 q11EdgeS003G026082F03AtanH1 q11EdgeS003G026082F03AtanH0 q11EdgeS003G026082F03AtanH1_exact hBridge33
theorem q11EdgeS003G026082F03AtanP0_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8427c95781e0ed64 : q11EdgeS003G026082F03AtanP1 = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP1_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP1 = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8427c95781e0ed64
  have hBridge2 : q11EdgeS003G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP0 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74138133614704042129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (74138133614704042129 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP0 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 0 q11EdgeS003G026082F03AtanP0 q11EdgeS003G026082F03AtanP1 q11EdgeS003G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b955fc1d24d154a : q11EdgeS003G026082F03AtanP2 = N3.frac (5496462855871709439855869723731406852641) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP2_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP2 = N3.frac (5496462855871709439855869723731406852641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2b955fc1d24d154a
  have hBridge2 : q11EdgeS003G026082F03AtanP1 = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8427c95781e0ed64
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74138133614704042129 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5496462855871709439855869723731406852641 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP1 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (5496462855871709439855869723731406852641) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5496462855871709439855869723731406852641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5496462855871709439855869723731406852641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP1 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 1 q11EdgeS003G026082F03AtanP1 q11EdgeS003G026082F03AtanP2 q11EdgeS003G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1c001ceb49c97151 : q11EdgeS003G026082F03AtanP3 = N3.frac (407497497616874560305636904945081831862736168279272558912689) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP3_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP3 = N3.frac (407497497616874560305636904945081831862736168279272558912689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c001ceb49c97151
  have hBridge2 : q11EdgeS003G026082F03AtanP2 = N3.frac (5496462855871709439855869723731406852641) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2b955fc1d24d154a
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5496462855871709439855869723731406852641 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (407497497616874560305636904945081831862736168279272558912689 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP2 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (407497497616874560305636904945081831862736168279272558912689) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (407497497616874560305636904945081831862736168279272558912689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (407497497616874560305636904945081831862736168279272558912689 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP2 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 2 q11EdgeS003G026082F03AtanP2 q11EdgeS003G026082F03AtanP3 q11EdgeS003G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ebcc231b8ce962e : q11EdgeS003G026082F03AtanP4 = N3.frac (30211103925977388138801166327951413680061922592502958247073264960976213488674881) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP4_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP4 = N3.frac (30211103925977388138801166327951413680061922592502958247073264960976213488674881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0ebcc231b8ce962e
  have hBridge2 : q11EdgeS003G026082F03AtanP3 = N3.frac (407497497616874560305636904945081831862736168279272558912689) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1c001ceb49c97151
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (407497497616874560305636904945081831862736168279272558912689 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (30211103925977388138801166327951413680061922592502958247073264960976213488674881 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP3 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (30211103925977388138801166327951413680061922592502958247073264960976213488674881) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30211103925977388138801166327951413680061922592502958247073264960976213488674881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (30211103925977388138801166327951413680061922592502958247073264960976213488674881 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP3 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 3 q11EdgeS003G026082F03AtanP3 q11EdgeS003G026082F03AtanP4 q11EdgeS003G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c180af64586ca33d : q11EdgeS003G026082F03AtanP5 = N3.frac (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP5_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP5 = N3.frac (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c180af64586ca33d
  have hBridge2 : q11EdgeS003G026082F03AtanP4 = N3.frac (30211103925977388138801166327951413680061922592502958247073264960976213488674881) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0ebcc231b8ce962e
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30211103925977388138801166327951413680061922592502958247073264960976213488674881 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP4 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP4 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 4 q11EdgeS003G026082F03AtanP4 q11EdgeS003G026082F03AtanP5 q11EdgeS003G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_72a661bbc380e78c : q11EdgeS003G026082F03AtanP6 = N3.frac (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanP6_exact : (q11EdgeS003G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G026082F03AtanP6 = N3.frac (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_72a661bbc380e78c
  have hBridge2 : q11EdgeS003G026082F03AtanP5 = N3.frac (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c180af64586ca33d
  have hBridge3 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8610350377 : Int) * (8610350377 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74138133614704042129 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082F03AtanDown ^ 2) = (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanDown) := pow_two q11EdgeS003G026082F03AtanDown
  have hBridge10 : (q11EdgeS003G026082F03AtanDown ^ 2) = N3.frac (74138133614704042129) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2239794859511821457304665025751800570961832290452580114045639924287146580981274198646475114608061649 : Int) * (74138133614704042129 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082F03AtanP5 * (q11EdgeS003G026082F03AtanDown ^ 2)) = N3.frac (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082F03AtanP5 * (q11EdgeS003G026082F03AtanDown ^ 2)) = q11EdgeS003G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082F03AtanDown ^ 2) 5 q11EdgeS003G026082F03AtanP5 q11EdgeS003G026082F03AtanP6 q11EdgeS003G026082F03AtanP5_exact hBridge19
def q11EdgeS003G026082F03AtanSeries : QI := ⟨((17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Rat) / (45045 * 2 ^ 481)), ((17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G026082F03AtanShifted : QI := ⟨((17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Rat) / (45045 * 2 ^ 481)), ((17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G026082F03AtanPositive : QI := ⟨((8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G026082F03AtanValue : QI := ⟨((1658315929531 : Rat) / 1099511627776), ((1658315929533 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eea460f8112c2ef7 : q11EdgeS003G026082F03AtanSeries.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c643c53450d4caf5 : q11EdgeS003G026082F03AtanSeries.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanSeries_exact : atser q11EdgeS003G026082F03AtanRatio = q11EdgeS003G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082F03AtanRatio q11EdgeS003G026082F03AtanDown q11EdgeS003G026082F03AtanUp q11EdgeS003G026082F03AtanH0 q11EdgeS003G026082F03AtanP6 q11EdgeS003G026082F03AtanSeries
    q11EdgeS003G026082F03AtanDown_exact q11EdgeS003G026082F03AtanUp_exact q11EdgeS003G026082F03AtanH0_exact q11EdgeS003G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03AtanDown = N3.frac (8610350377) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G026082F03AtanUp = N3.frac (68882803017) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082F03AtanH0 = N3.frac (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_86e827a1a4adaac1
  have hBridge7 : q11EdgeS003G026082F03AtanP6 = N3.frac (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_72a661bbc380e78c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8610350377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8610350377 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8610350377 : Int) * (8322128547776978719683851197312238180157049619241596953113060190390260332101085024675995687015265071392823578172117 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (71656442678793971230950825477589331401229046108244590779319089133950469827634722644328013766542261612222130411408776581838109 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) = N3.frac (71656442678793971230950825477589331401229046108244590779319089133950469827634722644328013766542261612222130411408776581838109) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8610350377 : Int) * (166054210564014687955579410664168400497411948343396425009666191677969072059055499257432277192886271033145348209925210721 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) = N3.frac (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat)) = N3.frac (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((71656442678793971230950825477589331401229046108244590779319089133950469827634722644328013766542261612222130411408776581838109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) - ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat))) = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((71656442678793971230950825477589331401229046108244590779319089133950469827634722644328013766542261612222130411408776581838109 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1429784934532301251071860537865660207614377956942867933542431522158555262198028684295155227979736805508367228455125813273366791817 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17596175125776349419406887839687237757204119352724055990062905946479456349816154171151432466989914983147426097496808995415383250547766150372573770833 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) + ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat))) = N3.frac (17596175125776349419406887839687237757204119352724055990062905946479456349816154171151432466989914983147426097496808995415383250547766150372573770833) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68882803017 : Int) * 137438953472 - (8610350377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G026082F03AtanUp - q11EdgeS003G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((17596175125776349419406887839687237757204119352724055990062905946479456349816154171151432466989914983147426097496808995415383250547766150372573770833 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) + ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F03AtanUp - q11EdgeS003G026082F03AtanDown)) = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082F03AtanSeries.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eea460f8112c2ef7
  have hBridge52 : q11EdgeS003G026082F03AtanSeries.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c643c53450d4caf5
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) - ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat))) = q11EdgeS003G026082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanH0) + ((q11EdgeS003G026082F03AtanDown * q11EdgeS003G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G026082F03AtanUp - q11EdgeS003G026082F03AtanDown)) = q11EdgeS003G026082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b65438135048b4cb : q11EdgeS003G026082F03AtanShifted.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_028e7e53fc09c396 : q11EdgeS003G026082F03AtanShifted.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanShifted_exact : atanS q11EdgeS003G026082F03AtanReduced = q11EdgeS003G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082F03AtanReduced q11EdgeS003G026082F03AtanRatio q11EdgeS003G026082F03AtanIndex q11EdgeS003G026082F03AtanSeries q11EdgeS003G026082F03AtanShifted
    q11EdgeS003G026082F03AtanIndex_exact q11EdgeS003G026082F03AtanRatio_exact q11EdgeS003G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03AtanSeries.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eea460f8112c2ef7
  have hBridge5 : q11EdgeS003G026082F03AtanSeries.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c643c53450d4caf5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G026082F03AtanSeries.lo) = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G026082F03AtanSeries.hi) = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G026082F03AtanShifted.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b65438135048b4cb
  have hBridge17 : q11EdgeS003G026082F03AtanShifted.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_028e7e53fc09c396
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G026082F03AtanSeries.lo) = q11EdgeS003G026082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G026082F03AtanSeries.hi) = q11EdgeS003G026082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G026082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61e93ce8227fb9a3 : q11EdgeS003G026082F03AtanPositive.lo = N3.frac (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c3bc942ff2c4481 : q11EdgeS003G026082F03AtanPositive.hi = N3.frac (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082F03AtanPositive_exact : atanP q11EdgeS003G026082F03AtanMagnitude = q11EdgeS003G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082F03AtanMagnitude q11EdgeS003G026082F03AtanReduced q11EdgeS003G026082F03AtanShifted q11EdgeS003G026082F03AtanPositive
    q11EdgeS003G026082F03AtanReduced_exact q11EdgeS003G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03AtanMagnitude = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (1873922347875237055509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1756523840487737055508 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082F03AtanShifted.lo = N3.frac (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b65438135048b4cb
  have hBridge24 : q11EdgeS003G026082F03AtanShifted.hi = N3.frac (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_028e7e53fc09c396
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (17596175126032134187656072311443443155065956573426866732970407837302735459363747114378526290866698388455250158517782024991588406680704167016018670673 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F03AtanShifted.hi) = N3.frac (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (17596175125776339510997291530839567829210591943698817222423664332404676900765705612363465434651132817721696197920746822430490056525880165940706479023 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F03AtanShifted.lo) = N3.frac (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082F03AtanPositive.lo = N3.frac (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61e93ce8227fb9a3
  have hBridge46 : q11EdgeS003G026082F03AtanPositive.hi = N3.frac (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c3bc942ff2c4481
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082F03AtanShifted.hi) = q11EdgeS003G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082F03AtanShifted.lo) = q11EdgeS003G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082F03AtanValue_exact : atanI q11EdgeS003G026082F03AtanArgument = q11EdgeS003G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082F03AtanArgument q11EdgeS003G026082F03AtanMagnitude q11EdgeS003G026082F03AtanPositive q11EdgeS003G026082F03AtanValue
    q11EdgeS003G026082F03AtanMagnitude_exact q11EdgeS003G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03AtanArgument = N3.frac (1873922347875237055509) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (1873922347875237055509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873922347875237055509 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082F03AtanPositive.lo = N3.frac (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_61e93ce8227fb9a3
  have hBridge10 : q11EdgeS003G026082F03AtanPositive.hi = N3.frac (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7c3bc942ff2c4481
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658315929531 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4617958137400602716631301456928076296100361998908770916087613568556458242611089734954067935391220970222623962086525757419697787231850832838883897393967892858404864 rfl
  have hInt13 : (8090437998184928209620988470801673416441594159527101163737178797692555052829561328653026819120457874311990674500323076855547778979071442436344780543598739948169139 : Int) * 1099511627776 < ((1658315929531 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 746237245632534416493395168439400214613047552190763137350600742903078118134772934354372784689917481959932347131452198525334487566486753053672902606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G026082F03AtanPositive.lo) = N3.frac (1658315929531) 1099511627776 := root129_rdn_cert (1658315929531 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658315929533 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4618165961300595886092730412191722203741178081550207403291102968361893137382185484797197958203604335544073895855011211018748827186482644600016603411404597911093247 rfl
  have hInt17 : (8090437998189807105915867857991418633316311969240243201566982255682466986986027788966410103803054633999733782195368265014919009891822861777595519303492832662788173 : Int) * 1099511627776 ≤ (1658315929533 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 746029421732541247031966213175754306972231469549326650147111343097643223363677184511242761877534116638482413362966744926283447611854941292540196588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G026082F03AtanPositive.hi) = N3.frac (1658315929533) 1099511627776 := root129_rup_cert (1658315929533 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082F03AtanValue.lo = N3.frac (1658315929531) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082F03AtanValue.hi = N3.frac (1658315929533) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658315929531 : Int) * 1099511627776 = (1658315929531 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082F03AtanPositive.lo) = q11EdgeS003G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658315929533 : Int) * 1099511627776 = (1658315929533 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082F03AtanPositive.hi) = q11EdgeS003G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082F03 : EV := ⟨⟨((5528519243789 : Rat) / 1099511627776), ((5528519243797 : Rat) / 1099511627776)⟩, ⟨((1942382289903 : Rat) / 1099511627776), ((121398893119 : Rat) / 68719476736)⟩, ⟨((1658315929531 : Rat) / 1099511627776), ((1658315929533 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082F03AtU_exact : edge q11EdgeS003G026082F03U q11EdgeS003G026082Y = q11EdgeS003G026082F03 := by
  refine q11Edge082_exact q11EdgeS003G026082F03U q11EdgeS003G026082Y q11EdgeS003G026082F03LogArgument q11EdgeS003G026082F03AtanArgument q11EdgeS003G026082F03LogValue q11EdgeS003G026082F03AtanValue q11EdgeS003G026082F03
    q11EdgeS003G026082F03LogArgument_exact q11EdgeS003G026082F03AtanArgument_exact q11EdgeS003G026082F03LogValue_exact q11EdgeS003G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082F03U = N3.frac (1873922347875237055509) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (1873922347875237055509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1873922347875237055509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082F03LogValue.lo = N3.frac (1942382289903) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082F03LogValue.hi = N3.frac (121398893119) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1942382289903 : Int) * (1099511627776 : Int) = (1942382289903 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) = N3.frac (1942382289903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (121398893119 : Int) * (68719476736 : Int) = (121398893119 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) = N3.frac (121398893119) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082F03AtanValue.lo = N3.frac (1658315929531) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082F03AtanValue.hi = N3.frac (1658315929533) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1942382289903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (842870662127 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (842870662127) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1873922347875237055509 : Int) * (842870662127 : Int) * (352844450391616702449272750080000 : Int) = (1579474170128183488563956683007643 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (1579474170128183488563956683007643) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1658315929531 : Int) * (2205277814947604390307954688 : Int) = (1216773843149087705689140625 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.lo) = N3.frac (1216773843149087705689140625) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1579474170128183488563956683007643 : Int) * 2205277814947604390307954688 + (1216773843149087705689140625 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (1774157985032037521474219183007643 : Int) * 352844450391616702449272750080000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.lo)) = N3.frac (1774157985032037521474219183007643) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((121398893119 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (52679416383 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (52679416383) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1873922347875237055509 : Int) * (52679416383 : Int) * (22052778149476043903079546880000 : Int) = (98717135633128588181989495003947 : Int) * 320910158181156205000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (98717135633128588181989495003947) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1658315929533 : Int) * (2205277814947604390307954688 : Int) = (1216773843150555187031484375 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.hi) = N3.frac (1216773843150555187031484375) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22052778149476043903079546880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((98717135633128588181989495003947 : Int) * 2205277814947604390307954688 + (1216773843150555187031484375 : Int) * 22052778149476043903079546880000) * (22052778149476043903079546880000 : Int) = (110884874064634140052304338753947 : Int) * 22052778149476043903079546880000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.hi)) = N3.frac (110884874064634140052304338753947) (22052778149476043903079546880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5528519243789 : Int) * 352844450391616702449272750080000 ≤ (1774157985032037521474219183007643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157722016032080722052405125971968 rfl
  have hInt80 : (1774157985032037521474219183007643 : Int) * 1099511627776 < ((5528519243789 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195122434359535980396867624108031 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.lo))) = N3.frac (5528519243789) 1099511627776 := root129_rdn_cert (5528519243789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22052778149476043903079546880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5528519243797 : Int)-1) * 22052778149476043903079546880000 < (110884874064634140052304338753947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398270140068450447654358351871 rfl
  have hInt84 : (110884874064634140052304338753947 : Int) * 1099511627776 ≤ (5528519243797 : Int) * 22052778149476043903079546880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21654508009407593455425188528128 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.hi))) = N3.frac (5528519243797) 1099511627776 := root129_rup_cert (5528519243797 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082F03.g.lo = N3.frac (5528519243789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5528519243789 : Int) * 1099511627776 = (5528519243789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.lo))) = q11EdgeS003G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082F03.g.hi = N3.frac (5528519243797) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5528519243797 : Int) * 1099511627776 = (5528519243797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082F03AtanValue.hi))) = q11EdgeS003G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082F03.l.lo = N3.frac (1942382289903) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1942382289903 : Int) * 1099511627776 = (1942382289903 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.lo) = q11EdgeS003G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082F03.l.hi = N3.frac (121398893119) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (121398893119 : Int) * 68719476736 = (121398893119 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082F03LogValue.hi) = q11EdgeS003G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082F03.a.lo = N3.frac (1658315929531) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658315929531 : Int) * 1099511627776 = (1658315929531 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082F03AtanValue.lo = q11EdgeS003G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082F03.a.hi = N3.frac (1658315929533) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658315929533 : Int) * 1099511627776 = (1658315929533 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082F03AtanValue.hi = q11EdgeS003G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082F03_exact : edge (q11EdgeS003G026082X + frequencyEdge 3) q11EdgeS003G026082Y = q11EdgeS003G026082F03 := by
  rw [q11EdgeS003G026082F03U_exact]
  exact q11EdgeS003G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
