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
def q11EdgeS003G026082P08U : Rat := ((349599096514745081759 : Rat) / 320910158181156205000)
def q11EdgeS003G026082P08LogArgument : Rat := ((136001937820738938846903728923079594534081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082P08AtanArgument : Rat := ((349599096514745081759 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082P08U_exact : q11EdgeS003G026082X - pinnedEdge 8 = q11EdgeS003G026082P08U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (40 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (349599096514745081759 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 8) = N3.frac (349599096514745081759) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P08U = N3.frac (349599096514745081759) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (349599096514745081759 : Int) * 320910158181156205000 = (349599096514745081759 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 8) = q11EdgeS003G026082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P08LogArgument_exact : q11EdgeS003G026082P08U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P08LogArgument := by
  have hBridge1 : q11EdgeS003G026082P08U = N3.frac (349599096514745081759) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (349599096514745081759 : Int) * (349599096514745081759 : Int) * (102983329623854696771278350610002025000000 : Int) = (122219528283926046771747478923079594534081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082P08U * q11EdgeS003G026082P08U) = N3.frac (122219528283926046771747478923079594534081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08U ^ 2) = (q11EdgeS003G026082P08U * q11EdgeS003G026082P08U) := pow_two q11EdgeS003G026082P08U
  have hBridge8 : (q11EdgeS003G026082P08U ^ 2) = N3.frac (122219528283926046771747478923079594534081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((122219528283926046771747478923079594534081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P08U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P08LogArgument = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 = (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P08U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P08AtanArgument_exact : q11EdgeS003G026082P08U / q11EdgeS003G026082Y = q11EdgeS003G026082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P08U = N3.frac (349599096514745081759) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (349599096514745081759 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (349599096514745081759 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P08U / q11EdgeS003G026082Y) = N3.frac (349599096514745081759) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P08AtanArgument = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (349599096514745081759 : Int) * 117398507387500000000 = (349599096514745081759 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P08U / q11EdgeS003G026082Y) = q11EdgeS003G026082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P08LogK : Int := 0
def q11EdgeS003G026082P08LogDown : Rat := ((1452038039361 : Rat) / 1099511627776)
def q11EdgeS003G026082P08LogUp : Rat := ((726019019681 : Rat) / 549755813888)
def q11EdgeS003G026082P08LogY : Rat := ((352526411585 : Rat) / 2551549667137)
theorem q11EdgeS003G026082P08LogK_exact : logRed q11EdgeS003G026082P08LogArgument = q11EdgeS003G026082P08LogK := by
  have hBridge1 : q11EdgeS003G026082P08LogArgument = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27789583264971257591662362551406613760321 : Int) * 136001937820738938846903728923079594534081 + (-36699504561283992595988508865813688670456 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P08LogArgument.num = (136001937820738938846903728923079594534081 : Int) ∧ q11EdgeS003G026082P08LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (27789583264971257591662362551406613760321) (-36699504561283992595988508865813688670456) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 136001937820738938846903728923079594534081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (136001937820738938846903728923079594534081 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 136001937820738938846903728923079594534081 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (136001937820738938846903728923079594534081 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P08LogArgument / pow2z (0 : Int)) = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (136001937820738938846903728923079594534081 : Int) * 3 ≤ (4 : Int) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3927505033201970544402215670769316397757 rfl
  have hBridge42 : (q11EdgeS003G026082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt45 : (2 : Int) * 102983329623854696771278350610002025000000 ≤ (136001937820738938846903728923079594534081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202039154214507422998154485549234733602243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 136001937820738938846903728923079594534081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G026082P08LogDown_exact : rdn (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK) = q11EdgeS003G026082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogArgument = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136001937820738938846903728923079594534081 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK) = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102983329623854696771278350610002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1452038039361 : Int) * 102983329623854696771278350610002025000000 ≤ (136001937820738938846903728923079594534081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81445227787846168446217743737766593233856 rfl
  have hInt18 : (136001937820738938846903728923079594534081 : Int) * 1099511627776 < ((1452038039361 : Int)+1) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21538101836008528325060606872235431766143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK)) = N3.frac (1452038039361) 1099511627776 := root129_rdn_cert (1452038039361 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P08LogDown = N3.frac (1452038039361) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452038039361 : Int) * 1099511627776 = (1452038039361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK)) = q11EdgeS003G026082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P08LogUp_exact : rup (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK) = q11EdgeS003G026082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G026082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogArgument = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136001937820738938846903728923079594534081 : Int) * 1 * (102983329623854696771278350610002025000000 : Int) = (136001937820738938846903728923079594534081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK) = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (102983329623854696771278350610002025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1452038039362 : Int)-1) * 102983329623854696771278350610002025000000 < (136001937820738938846903728923079594534081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81445227787846168446217743737766593233855 rfl
  have hInt18 : (136001937820738938846903728923079594534081 : Int) * 1099511627776 ≤ (1452038039362 : Int) * 102983329623854696771278350610002025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21538101836008528325060606872235431766144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK)) = N3.frac (1452038039362) 1099511627776 := root129_rup_cert (1452038039362 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P08LogUp = N3.frac (726019019681) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1452038039362 : Int) * 549755813888 = (726019019681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P08LogArgument / pow2z q11EdgeS003G026082P08LogK)) = q11EdgeS003G026082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P08LogY_exact : logCoordinate q11EdgeS003G026082P08LogDown = q11EdgeS003G026082P08LogY := by
  have hBridge1 : q11EdgeS003G026082P08LogDown = N3.frac (1452038039361) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1452038039361 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (352526411585 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P08LogDown - (1 : Rat)) = N3.frac (352526411585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1452038039361 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2551549667137 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P08LogDown + (1 : Rat)) = N3.frac (2551549667137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352526411585 : Int) * 1099511627776 * (2551549667137 : Int) = (352526411585 : Int) * 1099511627776 * (2551549667137 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P08LogDown - (1 : Rat)) / (q11EdgeS003G026082P08LogDown + (1 : Rat))) = N3.frac (352526411585) (2551549667137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P08LogDown = ((q11EdgeS003G026082P08LogDown - (1 : Rat)) / (q11EdgeS003G026082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P08LogDown = N3.frac (352526411585) (2551549667137) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt23 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (352526411585 : Int) * 2551549667137 = (352526411585 : Int) * 2551549667137 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P08LogDown = q11EdgeS003G026082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P08LogH0 : Rat := ((8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332 : Rat) / 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357)
def q11EdgeS003G026082P08LogH1 : Rat := ((419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991 : Rat) / 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453)
def q11EdgeS003G026082P08LogH2 : Rat := ((193877300075297861731675397963419769185506820660916923078690054192559454082912 : Rat) / 956153013097495489647908692573922688078044281871008797339365571305301660370185)
def q11EdgeS003G026082P08LogH3 : Rat := ((4259424994573429653649136983258449694396611082925039 : Rat) / 29373070023257587584436445685872539095685036962997173)
def q11EdgeS003G026082P08LogH4 : Rat := ((72732936580321261875454484 : Rat) / 644530164682826614279900131)
def q11EdgeS003G026082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P08LogP1 : Rat := ((124274870864996822212225 : Rat) / 6510405703866935497776769)
def q11EdgeS003G026082P08LogP2 : Rat := ((15444243528511636009894251008747585142939450625 : Rat) / 42385382428943127827469618594332668247741756079361)
def q11EdgeS003G026082P08LogP3 : Rat := ((1919331370113346432251212879277144637289494413441790536011238658890625 : Rat) / 275946035525972724285110733787567875347198926946900085812226716105426164609)
def q11EdgeS003G026082P08LogP4 : Rat := ((238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625 : Rat) / 1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321)
def q11EdgeS003G026082P08LogP5 : Rat := ((29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625 : Rat) / 11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849)
def q11EdgeS003G026082P08LogP6 : Rat := ((3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625 : Rat) / 76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881)
theorem q11EdgeS003G026082P08LogH6_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 6 0 = q11EdgeS003G026082P08LogH6 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P08LogH5_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 5 1 = q11EdgeS003G026082P08LogH5 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6510405703866935497776769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH6)) = q11EdgeS003G026082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 5 0 q11EdgeS003G026082P08LogH6 q11EdgeS003G026082P08LogH5 q11EdgeS003G026082P08LogH6_exact hBridge32
theorem q11EdgeS003G026082P08LogH4_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 4 2 = q11EdgeS003G026082P08LogH4 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH4 = N3.frac (72732936580321261875454484) (644530164682826614279900131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71614462742536290475544459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (1 : Int) * (71614462742536290475544459 : Int) = (124274870864996822212225 : Int) * 6510405703866935497776769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH5) = N3.frac (124274870864996822212225) (71614462742536290475544459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71614462742536290475544459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (644530164682826614279900131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71614462742536290475544459 + (124274870864996822212225 : Int) * 9) * (644530164682826614279900131 : Int) = (72732936580321261875454484 : Int) * 9 * 71614462742536290475544459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH5)) = N3.frac (72732936580321261875454484) (644530164682826614279900131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (644530164682826614279900131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (644530164682826614279900131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72732936580321261875454484 : Int) * 644530164682826614279900131 = (72732936580321261875454484 : Int) * 644530164682826614279900131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH5)) = q11EdgeS003G026082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 4 1 q11EdgeS003G026082P08LogH5 q11EdgeS003G026082P08LogH4 q11EdgeS003G026082P08LogH5_exact hBridge32
theorem q11EdgeS003G026082P08LogH3_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 3 3 = q11EdgeS003G026082P08LogH3 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH3 = N3.frac (4259424994573429653649136983258449694396611082925039) (29373070023257587584436445685872539095685036962997173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH4 = N3.frac (72732936580321261875454484) (644530164682826614279900131) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (644530164682826614279900131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4196152860465369654919492240838934156526433851856739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (72732936580321261875454484 : Int) * (4196152860465369654919492240838934156526433851856739 : Int) = (9038876301151428389949248917073648267168175866900 : Int) * 6510405703866935497776769 * 644530164682826614279900131 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH4) = N3.frac (9038876301151428389949248917073648267168175866900) (4196152860465369654919492240838934156526433851856739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4196152860465369654919492240838934156526433851856739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29373070023257587584436445685872539095685036962997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4196152860465369654919492240838934156526433851856739 + (9038876301151428389949248917073648267168175866900 : Int) * 7) * (29373070023257587584436445685872539095685036962997173 : Int) = (4259424994573429653649136983258449694396611082925039 : Int) * 7 * 4196152860465369654919492240838934156526433851856739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH4)) = N3.frac (4259424994573429653649136983258449694396611082925039) (29373070023257587584436445685872539095685036962997173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29373070023257587584436445685872539095685036962997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29373070023257587584436445685872539095685036962997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4259424994573429653649136983258449694396611082925039 : Int) * 29373070023257587584436445685872539095685036962997173 = (4259424994573429653649136983258449694396611082925039 : Int) * 29373070023257587584436445685872539095685036962997173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH4)) = q11EdgeS003G026082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 3 2 q11EdgeS003G026082P08LogH4 q11EdgeS003G026082P08LogH3 q11EdgeS003G026082P08LogH4_exact hBridge32
theorem q11EdgeS003G026082P08LogH2_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 2 4 = q11EdgeS003G026082P08LogH2 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH2 = N3.frac (193877300075297861731675397963419769185506820660916923078690054192559454082912) (956153013097495489647908692573922688078044281871008797339365571305301660370185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH3 = N3.frac (4259424994573429653649136983258449694396611082925039) (29373070023257587584436445685872539095685036962997173) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29373070023257587584436445685872539095685036962997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191230602619499097929581738514784537615608856374201759467873114261060332074037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (4259424994573429653649136983258449694396611082925039 : Int) * (191230602619499097929581738514784537615608856374201759467873114261060332074037 : Int) = (529339491159752760418731889727046313979592857343032722163387986299824401775 : Int) * 6510405703866935497776769 * 29373070023257587584436445685872539095685036962997173 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH3) = N3.frac (529339491159752760418731889727046313979592857343032722163387986299824401775) (191230602619499097929581738514784537615608856374201759467873114261060332074037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191230602619499097929581738514784537615608856374201759467873114261060332074037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (956153013097495489647908692573922688078044281871008797339365571305301660370185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191230602619499097929581738514784537615608856374201759467873114261060332074037 + (529339491159752760418731889727046313979592857343032722163387986299824401775 : Int) * 5) * (956153013097495489647908692573922688078044281871008797339365571305301660370185 : Int) = (193877300075297861731675397963419769185506820660916923078690054192559454082912 : Int) * 5 * 191230602619499097929581738514784537615608856374201759467873114261060332074037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH3)) = N3.frac (193877300075297861731675397963419769185506820660916923078690054192559454082912) (956153013097495489647908692573922688078044281871008797339365571305301660370185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (956153013097495489647908692573922688078044281871008797339365571305301660370185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956153013097495489647908692573922688078044281871008797339365571305301660370185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193877300075297861731675397963419769185506820660916923078690054192559454082912 : Int) * 956153013097495489647908692573922688078044281871008797339365571305301660370185 = (193877300075297861731675397963419769185506820660916923078690054192559454082912 : Int) * 956153013097495489647908692573922688078044281871008797339365571305301660370185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH3)) = q11EdgeS003G026082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 2 3 q11EdgeS003G026082P08LogH3 q11EdgeS003G026082P08LogH2 q11EdgeS003G026082P08LogH3_exact hBridge32
theorem q11EdgeS003G026082P08LogH1_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 1 5 = q11EdgeS003G026082P08LogH1 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH1 = N3.frac (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991) (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH2 = N3.frac (193877300075297861731675397963419769185506820660916923078690054192559454082912) (956153013097495489647908692573922688078044281871008797339365571305301660370185) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (956153013097495489647908692573922688078044281871008797339365571305301660370185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (193877300075297861731675397963419769185506820660916923078690054192559454082912 : Int) * (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) = (4818815286102376088440111214775396250181409990394490708563093867784345584674311720045946929681999840 : Int) * 6510405703866935497776769 * 956153013097495489647908692573922688078044281871008797339365571305301660370185 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH2) = N3.frac (4818815286102376088440111214775396250181409990394490708563093867784345584674311720045946929681999840) (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 + (4818815286102376088440111214775396250181409990394490708563093867784345584674311720045946929681999840 : Int) * 3) * (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) = (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991 : Int) * 3 * 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH2)) = N3.frac (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991) (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991 : Int) * 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 = (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991 : Int) * 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH2)) = q11EdgeS003G026082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 1 4 q11EdgeS003G026082P08LogH2 q11EdgeS003G026082P08LogH1 q11EdgeS003G026082P08LogH2_exact hBridge32
theorem q11EdgeS003G026082P08LogH0_exact : hsum (q11EdgeS003G026082P08LogY ^ 2) 0 6 = q11EdgeS003G026082P08LogH0 := by
  have hBridge1 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt2 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge6 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge8 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P08LogH0 = N3.frac (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332) (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P08LogH1 = N3.frac (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991) (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453) := rfl
  have hInt19 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124274870864996822212225 : Int) * (419815083968735130700503910932137834180174734245729412798491248682806071286952565339396240421750881991 : Int) * (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) = (52172465347392355981952424076538338032607498405059643216846928244114376880995505710947911219100443574532685891418113532539975 : Int) * 6510405703866935497776769 * 1244988806047898263836191399152087313789979972766004766269784464445065177106834760858050880476206646453 := rfl
  have hBridge23 : ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH1) = N3.frac (52172465347392355981952424076538338032607498405059643216846928244114376880995505710947911219100443574532685891418113532539975) (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 + (52172465347392355981952424076538338032607498405059643216846928244114376880995505710947911219100443574532685891418113532539975 : Int) * 1) * (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) = (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332 : Int) * 1 * 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH1)) = N3.frac (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332) (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332 : Int) * 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 = (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332 : Int) * 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P08LogY ^ 2) * q11EdgeS003G026082P08LogH1)) = q11EdgeS003G026082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 0 5 q11EdgeS003G026082P08LogH1 q11EdgeS003G026082P08LogH0 q11EdgeS003G026082P08LogH1_exact hBridge32
theorem q11EdgeS003G026082P08LogP0_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P08LogP0 := by
  have hBridge1 : q11EdgeS003G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P08LogP1_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P08LogP1 := by
  have hBridge1 : q11EdgeS003G026082P08LogP1 = N3.frac (124274870864996822212225) (6510405703866935497776769) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124274870864996822212225 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 1 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP0 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124274870864996822212225 : Int) * 6510405703866935497776769 = (124274870864996822212225 : Int) * 6510405703866935497776769 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP0 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 0 q11EdgeS003G026082P08LogP0 q11EdgeS003G026082P08LogP1 q11EdgeS003G026082P08LogP0_exact hBridge19
theorem q11EdgeS003G026082P08LogP2_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P08LogP2 := by
  have hBridge1 : q11EdgeS003G026082P08LogP2 = N3.frac (15444243528511636009894251008747585142939450625) (42385382428943127827469618594332668247741756079361) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP1 = N3.frac (124274870864996822212225) (6510405703866935497776769) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42385382428943127827469618594332668247741756079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124274870864996822212225 : Int) * (124274870864996822212225 : Int) * (42385382428943127827469618594332668247741756079361 : Int) = (15444243528511636009894251008747585142939450625 : Int) * 6510405703866935497776769 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP1 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (15444243528511636009894251008747585142939450625) (42385382428943127827469618594332668247741756079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42385382428943127827469618594332668247741756079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42385382428943127827469618594332668247741756079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15444243528511636009894251008747585142939450625 : Int) * 42385382428943127827469618594332668247741756079361 = (15444243528511636009894251008747585142939450625 : Int) * 42385382428943127827469618594332668247741756079361 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP1 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 1 q11EdgeS003G026082P08LogP1 q11EdgeS003G026082P08LogP2 q11EdgeS003G026082P08LogP1_exact hBridge19
theorem q11EdgeS003G026082P08LogP3_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P08LogP3 := by
  have hBridge1 : q11EdgeS003G026082P08LogP3 = N3.frac (1919331370113346432251212879277144637289494413441790536011238658890625) (275946035525972724285110733787567875347198926946900085812226716105426164609) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP2 = N3.frac (15444243528511636009894251008747585142939450625) (42385382428943127827469618594332668247741756079361) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (42385382428943127827469618594332668247741756079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275946035525972724285110733787567875347198926946900085812226716105426164609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15444243528511636009894251008747585142939450625 : Int) * (124274870864996822212225 : Int) * (275946035525972724285110733787567875347198926946900085812226716105426164609 : Int) = (1919331370113346432251212879277144637289494413441790536011238658890625 : Int) * 42385382428943127827469618594332668247741756079361 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP2 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (1919331370113346432251212879277144637289494413441790536011238658890625) (275946035525972724285110733787567875347198926946900085812226716105426164609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275946035525972724285110733787567875347198926946900085812226716105426164609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275946035525972724285110733787567875347198926946900085812226716105426164609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1919331370113346432251212879277144637289494413441790536011238658890625 : Int) * 275946035525972724285110733787567875347198926946900085812226716105426164609 = (1919331370113346432251212879277144637289494413441790536011238658890625 : Int) * 275946035525972724285110733787567875347198926946900085812226716105426164609 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP2 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 2 q11EdgeS003G026082P08LogP2 q11EdgeS003G026082P08LogP3 q11EdgeS003G026082P08LogP2_exact hBridge19
theorem q11EdgeS003G026082P08LogP4_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P08LogP4 := by
  have hBridge1 : q11EdgeS003G026082P08LogP4 = N3.frac (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625) (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP3 = N3.frac (1919331370113346432251212879277144637289494413441790536011238658890625) (275946035525972724285110733787567875347198926946900085812226716105426164609) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (275946035525972724285110733787567875347198926946900085812226716105426164609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1919331370113346432251212879277144637289494413441790536011238658890625 : Int) * (124274870864996822212225 : Int) * (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 : Int) = (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625 : Int) * 275946035525972724285110733787567875347198926946900085812226716105426164609 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP3 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625) (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625 : Int) * 1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 = (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625 : Int) * 1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP3 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 3 q11EdgeS003G026082P08LogP3 q11EdgeS003G026082P08LogP4 q11EdgeS003G026082P08LogP3_exact hBridge19
theorem q11EdgeS003G026082P08LogP5_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P08LogP5 := by
  have hBridge1 : q11EdgeS003G026082P08LogP5 = N3.frac (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625) (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP4 = N3.frac (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625) (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (238524658167973549053263831619135236575062492390552153692692850404688758822667794976812890625 : Int) * (124274870864996822212225 : Int) * (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 : Int) = (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625 : Int) * 1796520643647760842476466665443127436926378027079371957099256081450310500875663435581603002130168321 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP4 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625) (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625 : Int) * 11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 = (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625 : Int) * 11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP4 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 4 q11EdgeS003G026082P08LogP4 q11EdgeS003G026082P08LogP5 q11EdgeS003G026082P08LogP4_exact hBridge19
theorem q11EdgeS003G026082P08LogP6_exact : (q11EdgeS003G026082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P08LogP6 := by
  have hBridge1 : q11EdgeS003G026082P08LogP6 = N3.frac (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625) (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881) := rfl
  have hBridge2 : q11EdgeS003G026082P08LogP5 = N3.frac (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625) (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849) := rfl
  have hBridge3 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hInt4 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge8 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge10 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge9.trans hBridge8
  have hInt11 : (11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29642621091942422306587343441002430563709147174730054079748857150991953932757323731797251054577480618212709462890625 : Int) * (124274870864996822212225 : Int) * (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 : Int) = (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625 : Int) * 11696078245519080430505886204745431768780737243647129966527068649523656921068135186932079760135521679290030377421439253534849 * 6510405703866935497776769 := rfl
  have hBridge15 : (q11EdgeS003G026082P08LogP5 * (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625) (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625 : Int) * 76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 = (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625 : Int) * 76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 := rfl
  have hBridge19 : (q11EdgeS003G026082P08LogP5 * (q11EdgeS003G026082P08LogY ^ 2)) = q11EdgeS003G026082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08LogY ^ 2) 5 q11EdgeS003G026082P08LogP5 q11EdgeS003G026082P08LogP6 q11EdgeS003G026082P08LogP5_exact hBridge19
def q11EdgeS003G026082P08LogPositive : QI := ⟨((152888195467 : Rat) / 549755813888), ((152888195483 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082P08LogPositive_exact : logPos q11EdgeS003G026082P08LogArgument q11EdgeS003G026082P08LogK = q11EdgeS003G026082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P08LogArgument q11EdgeS003G026082P08LogK q11EdgeS003G026082P08LogDown q11EdgeS003G026082P08LogUp q11EdgeS003G026082P08LogY q11EdgeS003G026082P08LogH0 q11EdgeS003G026082P08LogP6 q11EdgeS003G026082P08LogPositive
    q11EdgeS003G026082P08LogDown_exact q11EdgeS003G026082P08LogUp_exact q11EdgeS003G026082P08LogY_exact q11EdgeS003G026082P08LogH0_exact q11EdgeS003G026082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08LogDown = N3.frac (1452038039361) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P08LogUp = N3.frac (726019019681) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082P08LogY = N3.frac (352526411585) (2551549667137) := rfl
  have hBridge7 : q11EdgeS003G026082P08LogH0 = N3.frac (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332) (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357) := rfl
  have hBridge8 : q11EdgeS003G026082P08LogP6 = N3.frac (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625) (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1452038039361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1452038039360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2551549667137 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2551549667136 rfl
  have hInt15 : (0 : Int) * 2551549667137 ≤ (352526411585 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352526411585 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352526411585 : Int) * (8157554689492115094322531563965122553797658408252520710020105502364008623181213190254879184993016967322523737444475516232190332 : Int) * (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) = (2875753481995044240353335858857522547985039632836864076434284145951497694386069533147422450623297654773228498507283651919724477404689796220 : Int) * 2551549667137 * 8105382224144722738340579139888584215765050909847461066803258574119894246300217684543931273773916523747991051553057402699650357 := rfl
  have hBridge21 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0) = N3.frac (2875753481995044240353335858857522547985039632836864076434284145951497694386069533147422450623297654773228498507283651919724477404689796220) (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2875753481995044240353335858857522547985039632836864076434284145951497694386069533147422450623297654773228498507283651919724477404689796220 : Int) * (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) = (5751506963990088480706671717715045095970079265673728152868568291902995388772139066294844901246595309546456997014567303839448954809379592440 : Int) * 1 * 20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) = N3.frac (5751506963990088480706671717715045095970079265673728152868568291902995388772139066294844901246595309546456997014567303839448954809379592440) (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (194290848318631044724963015898914701746201962365392651545987206786233761237635478401293932201863750950651416855231059960260486722594622982089588032423425715461697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352526411585 : Int) * (3683832908301175626207512613193372043894126876601266420708708101116077166854120656591772389774204848282244993426797075703659824355712890625 : Int) * (194290848318631044724963015898914701746201962365392651545987206786233761237635478401293932201863750950651416855231059960260486722594622982089588032423425715461697 : Int) = (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 2551549667137 * 76146214522501400845896339741140889655927540477906197269611706037896599372934583086523118156104497166844724697798066682376734462801664272163964122881 := rfl
  have hBridge31 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) = N3.frac (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625) (194290848318631044724963015898914701746201962365392651545987206786233761237635478401293932201863750950651416855231059960260486722594622982089588032423425715461697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2551549667137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (352526411585 : Int) * (352526411585 : Int) * (6510405703866935497776769 : Int) = (124274870864996822212225 : Int) * 2551549667137 * 2551549667137 := rfl
  have hBridge36 : (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) = N3.frac (124274870864996822212225) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082P08LogY ^ 2) = (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogY) := pow_two q11EdgeS003G026082P08LogY
  have hBridge38 : (q11EdgeS003G026082P08LogY ^ 2) = N3.frac (124274870864996822212225) (6510405703866935497776769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6510405703866935497776769 - (124274870864996822212225 : Int) * 1) * (6510405703866935497776769 : Int) = (6386130833001938675564544 : Int) * 1 * 6510405703866935497776769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2)) = N3.frac (6386130833001938675564544) (6510405703866935497776769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (194290848318631044724963015898914701746201962365392651545987206786233761237635478401293932201863750950651416855231059960260486722594622982089588032423425715461697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6510405703866935497776769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (190582097868454482107135848133479195080891340247152851438435178784167818017039487962183102400272108039823767230988325763475476557076334566479634306910469878710272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6386130833001938675564544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 6510405703866935497776769 * (190582097868454482107135848133479195080891340247152851438435178784167818017039487962183102400272108039823767230988325763475476557076334566479634306910469878710272 : Int) = (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 194290848318631044724963015898914701746201962365392651545987206786233761237635478401293932201863750950651416855231059960260486722594622982089588032423425715461697 * (6386130833001938675564544 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))) = N3.frac (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625) (190582097868454482107135848133479195080891340247152851438435178784167818017039487962183102400272108039823767230988325763475476557076334566479634306910469878710272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (190582097868454482107135848133479195080891340247152851438435178784167818017039487962183102400272108039823767230988325763475476557076334566479634306910469878710272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * (95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 : Int) = (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 1 * 190582097868454482107135848133479195080891340247152851438435178784167818017039487962183102400272108039823767230988325763475476557076334566479634306910469878710272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2)))) = N3.frac (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625) (95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G026082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G026082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G026082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((726019019681 : Int) * 1099511627776 - (1452038039361 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1452038039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1452038039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1452038039361 : Int) = (1 : Int) * 1099511627776 * (1452038039361 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) / q11EdgeS003G026082P08LogDown) = N3.frac (1) (1452038039361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((5751506963990088480706671717715045095970079265673728152868568291902995388772139066294844901246595309546456997014567303839448954809379592440 : Int) * 95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 - (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909) * (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) = (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485 : Int) * 20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 * 95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) = N3.frac (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485) (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485 : Int) * 1 + (0 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) * (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) = (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogK : Rat) * L2.lo)) = N3.frac (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485) (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((5751506963990088480706671717715045095970079265673728152868568291902995388772139066294844901246595309546456997014567303839448954809379592440 : Int) * 95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 + (1298648396042147801943799704097685574339853657464948552158997799447670017183036458238921596802180383561649178800580685477782786731650849926558837890625 : Int) * 20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909) * (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) = (291506952069542870920347706119582402407014031295755422670001845259265918295995142887416199042747582628705646422625840087076756486510892245820069247964210785324235 : Int) * 20681285316034624027528059852122522815001507836819148280446421335462557406876961926768708711251241123962010723262658222752946633589633217909 * 95291048934227241053567924066739597540445670123576425719217589392083909008519743981091551200136054019911883615494162881737738278538167283239817153455234939355136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) = N3.frac (291506952069542870920347706119582402407014031295755422670001845259265918295995142887416199042747582628705646422625840087076756486510892245820069247964210785324235) (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1452038039361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((291506952069542870920347706119582402407014031295755422670001845259265918295995142887416199042747582628705646422625840087076756486510892245820069247964210785324235 : Int) * 1452038039361 + (1 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) * (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) = (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 * 1452038039361 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) / q11EdgeS003G026082P08LogDown)) = N3.frac (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771) (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771 : Int) * 1 + (0 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) * (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Int) = (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) / q11EdgeS003G026082P08LogDown)) + ((q11EdgeS003G026082P08LogK : Rat) * L2.hi)) = N3.frac (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771) (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (305776390934 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 ≤ (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 935033647877470357348617923039142012984238674991754172281239735367634048398946674974267688975561315514883029545057648384604291618903895098711556353314595427844096 rfl
  have hInt114 : (291506952040972606207420454476818808916864948660278642205772977111767966708146402509389396961491307499057677984269558153463981405999670937723750549579916351730485 : Int) * 1099511627776 < ((305776390934 : Int)+1) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113167890399029294240629241694993559960663696367586510630153747945288950694770508817739374225935278704147690225378143314510829445015945016926432334692988905062399 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogK : Rat) * L2.lo))) = N3.frac (305776390934) 1099511627776 := root129_rdn_cert (305776390934 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((305776390966 : Int)-1) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 < (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647842945660889438210535833499705585534290918724289058913475221529536617949088908151306294967033493738059576779795334833871188468888636969312046742782449503174655 rfl
  have hInt118 : (291506952070264753894390027264283467109284583324609835545987732316788443885662075339744298533054091842133247797035609681004391166259966644327961218041097309293771 : Int) * 1099511627776 ≤ (305776390966 : Int) * 1048201538276499651589247164734135572944902371359340682911393483312922999093717183792007063201496594219030719770435791699115121063919840115637988688007584332906496 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 400358592615610213378711331234429987410611452635051623997918261783386381144628275640700768234463100480971142990640456865243932595031203146325941945225134829731840 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) / q11EdgeS003G026082P08LogDown)) + ((q11EdgeS003G026082P08LogK : Rat) * L2.hi))) = N3.frac (305776390966) 1099511627776 := root129_rup_cert (305776390966 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082P08LogPositive.lo = N3.frac (152888195467) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G026082P08LogPositive.hi = N3.frac (152888195483) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (305776390934 : Int) * 549755813888 = (152888195467 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogK : Rat) * L2.lo))) = q11EdgeS003G026082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (305776390966 : Int) * 549755813888 = (152888195483 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P08LogY * q11EdgeS003G026082P08LogP6) / ((1 : Rat) - (q11EdgeS003G026082P08LogY ^ 2))))) + ((q11EdgeS003G026082P08LogUp - q11EdgeS003G026082P08LogDown) / q11EdgeS003G026082P08LogDown)) + ((q11EdgeS003G026082P08LogK : Rat) * L2.hi))) = q11EdgeS003G026082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082P08LogValue : QI := ⟨((152888195467 : Rat) / 549755813888), ((152888195483 : Rat) / 549755813888)⟩
theorem q11EdgeS003G026082P08LogValue_exact : logI q11EdgeS003G026082P08LogArgument = q11EdgeS003G026082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P08LogArgument q11EdgeS003G026082P08LogK q11EdgeS003G026082P08LogPositive q11EdgeS003G026082P08LogValue q11EdgeS003G026082P08LogK_exact q11EdgeS003G026082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08LogArgument = N3.frac (136001937820738938846903728923079594534081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (136001937820738938846903728923079594534081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136001937820738938846903728923079594534080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P08LogPositive.lo = N3.frac (152888195467) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082P08LogPositive.hi = N3.frac (152888195483) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G026082P08LogValue.lo = N3.frac (152888195467) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082P08LogValue.hi = N3.frac (152888195483) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (152888195467 : Int) * 549755813888 = (152888195467 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082P08LogPositive.lo = q11EdgeS003G026082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152888195483 : Int) * 549755813888 = (152888195483 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G026082P08LogPositive.hi = q11EdgeS003G026082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P08AtanMagnitude : Rat := ((349599096514745081759 : Rat) / 117398507387500000000)
def q11EdgeS003G026082P08AtanReduced : Rat := ((117398507387500000000 : Rat) / 349599096514745081759)
def q11EdgeS003G026082P08AtanRatio : Rat := ((119994933035254918241 : Rat) / 1515794893446480327036)
def q11EdgeS003G026082P08AtanDown : Rat := ((87040683879 : Rat) / 1099511627776)
def q11EdgeS003G026082P08AtanUp : Rat := ((10880085485 : Rat) / 137438953472)
def q11EdgeS003G026082P08AtanIndex : Nat := 1
theorem q11EdgeS003G026082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P08AtanArgument = q11EdgeS003G026082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P08AtanArgument = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (349599096514745081759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349599096514745081759 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P08AtanMagnitude = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (349599096514745081759 : Int) * 117398507387500000000 = (349599096514745081759 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082P08AtanArgument = q11EdgeS003G026082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P08AtanMagnitude = q11EdgeS003G026082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P08AtanMagnitude = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (349599096514745081759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232200589127245081758 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (349599096514745081759 : Int) = (117398507387500000000 : Int) * 1 * (349599096514745081759 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P08AtanMagnitude) = N3.frac (117398507387500000000) (349599096514745081759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P08AtanReduced = N3.frac (117398507387500000000) (349599096514745081759) := rfl
  have hInt14 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 349599096514745081759 = (117398507387500000000 : Int) * 349599096514745081759 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P08AtanMagnitude) = q11EdgeS003G026082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P08AtanIndex_exact : atIdx q11EdgeS003G026082P08AtanReduced = q11EdgeS003G026082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P08AtanReduced = N3.frac (117398507387500000000) (349599096514745081759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (349599096514745081759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349599096514745081758 rfl
  have hInt12 : (1 : Int) * 349599096514745081759 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 589588962585254918241 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (349599096514745081759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349599096514745081758 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 349599096514745081759 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109609230444235245276 rfl
  have hBridge25 : q11EdgeS003G026082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P08AtanIndex]
theorem q11EdgeS003G026082P08AtanRatio_exact : (q11EdgeS003G026082P08AtanReduced - (q11EdgeS003G026082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P08AtanReduced * ((q11EdgeS003G026082P08AtanIndex : Rat) / 4)) = q11EdgeS003G026082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P08AtanReduced = N3.frac (117398507387500000000) (349599096514745081759) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1398396386058980327036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 349599096514745081759) * (1398396386058980327036 : Int) = (119994933035254918241 : Int) * 349599096514745081759 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P08AtanReduced - ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (119994933035254918241) (1398396386058980327036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (349599096514745081759 : Int) = (29349626846875000000 : Int) * 349599096514745081759 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P08AtanReduced * ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (349599096514745081759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 349599096514745081759 + (29349626846875000000 : Int) * 1) * (349599096514745081759 : Int) = (378948723361620081759 : Int) * 1 * 349599096514745081759 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P08AtanReduced * ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (378948723361620081759) (349599096514745081759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1398396386058980327036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (349599096514745081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1515794893446480327036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (378948723361620081759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (119994933035254918241 : Int) * 349599096514745081759 * (1515794893446480327036 : Int) = (119994933035254918241 : Int) * 1398396386058980327036 * (378948723361620081759 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P08AtanReduced - ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P08AtanReduced * ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (119994933035254918241) (1515794893446480327036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P08AtanRatio = N3.frac (119994933035254918241) (1515794893446480327036) := rfl
  have hInt35 : (1515794893446480327036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1515794893446480327036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (119994933035254918241 : Int) * 1515794893446480327036 = (119994933035254918241 : Int) * 1515794893446480327036 := rfl
  have hBridge38 : ((q11EdgeS003G026082P08AtanReduced - ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P08AtanReduced * ((q11EdgeS003G026082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P08AtanDown_exact : rdn q11EdgeS003G026082P08AtanRatio = q11EdgeS003G026082P08AtanDown := by
  have hBridge1 : q11EdgeS003G026082P08AtanRatio = N3.frac (119994933035254918241) (1515794893446480327036) := rfl
  have hInt2 : 0 < (1515794893446480327036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87040683879 : Int) * 1515794893446480327036 ≤ (119994933035254918241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 587668599538691609372 rfl
  have hInt4 : (119994933035254918241 : Int) * 1099511627776 < ((87040683879 : Int)+1) * 1515794893446480327036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928126293907788717663 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P08AtanRatio) = N3.frac (87040683879) 1099511627776 := root129_rdn_cert (87040683879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87040683879 : Int) * 1099511627776 = (87040683879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P08AtanRatio) = q11EdgeS003G026082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P08AtanUp_exact : rup q11EdgeS003G026082P08AtanRatio = q11EdgeS003G026082P08AtanUp := by
  have hBridge1 : q11EdgeS003G026082P08AtanRatio = N3.frac (119994933035254918241) (1515794893446480327036) := rfl
  have hInt2 : 0 < (1515794893446480327036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87040683880 : Int)-1) * 1515794893446480327036 < (119994933035254918241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 587668599538691609371 rfl
  have hInt4 : (119994933035254918241 : Int) * 1099511627776 ≤ (87040683880 : Int) * 1515794893446480327036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928126293907788717664 rfl
  have hBridge5 : (rup q11EdgeS003G026082P08AtanRatio) = N3.frac (87040683880) 1099511627776 := root129_rup_cert (87040683880 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P08AtanUp = N3.frac (10880085485) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87040683880 : Int) * 137438953472 = (10880085485 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P08AtanRatio) = q11EdgeS003G026082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P08AtanH0 : Rat := ((992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G026082P08AtanH1 : Rat := ((819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G026082P08AtanH2 : Rat := ((135441192078216181142282105659827505564160799023232864307298356193750570477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082P08AtanH3 : Rat := ((15998560144934367600380780141023871881419399657255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082P08AtanH4 : Rat := ((13229999289909804827388167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P08AtanP1 : Rat := ((7576080650124010486641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082P08AtanP2 : Rat := ((57396998017183449396491305794096937639462881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082P08AtanP3 : Rat := ((434844286053189728128855391359720578064042913319150271678665872721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082P08AtanP4 : Rat := ((3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082P08AtanP5 : Rat := ((24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082P08AtanP6 : Rat := ((189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082P08AtanH6_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 6 0 = q11EdgeS003G026082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P08AtanH5_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 5 1 = q11EdgeS003G026082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7576080650124010486641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH6)) = q11EdgeS003G026082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 5 0 q11EdgeS003G026082P08AtanH6 q11EdgeS003G026082P08AtanH5 q11EdgeS003G026082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2da1232bd5facbd6 : q11EdgeS003G026082P08AtanH4 = N3.frac (13229999289909804827388167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanH4_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 4 2 = q11EdgeS003G026082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH4 = N3.frac (13229999289909804827388167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2da1232bd5facbd6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7576080650124010486641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7576080650124010486641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH5) = N3.frac (-7576080650124010486641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7576080650124010486641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229999289909804827388167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH5)) = N3.frac (13229999289909804827388167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229999289909804827388167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229999289909804827388167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH5)) = q11EdgeS003G026082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 4 1 q11EdgeS003G026082P08AtanH5 q11EdgeS003G026082P08AtanH4 q11EdgeS003G026082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd3bbe322277bf74 : q11EdgeS003G026082P08AtanH3 = N3.frac (15998560144934367600380780141023871881419399657255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanH3_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 3 3 = q11EdgeS003G026082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH3 = N3.frac (15998560144934367600380780141023871881419399657255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd3bbe322277bf74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH4 = N3.frac (13229999289909804827388167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2da1232bd5facbd6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7576080650124010486641 : Int) * (13229999289909804827388167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-11136837957937785694250431265034476399408330783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH4) = N3.frac (-11136837957937785694250431265034476399408330783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-11136837957937785694250431265034476399408330783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15998560144934367600380780141023871881419399657255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH4)) = N3.frac (15998560144934367600380780141023871881419399657255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15998560144934367600380780141023871881419399657255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15998560144934367600380780141023871881419399657255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH4)) = q11EdgeS003G026082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 3 2 q11EdgeS003G026082P08AtanH4 q11EdgeS003G026082P08AtanH3 q11EdgeS003G026082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_839141ceaa07a96f : q11EdgeS003G026082P08AtanH2 = N3.frac (135441192078216181142282105659827505564160799023232864307298356193750570477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanH2_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 2 4 = q11EdgeS003G026082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH2 = N3.frac (135441192078216181142282105659827505564160799023232864307298356193750570477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_839141ceaa07a96f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH3 = N3.frac (15998560144934367600380780141023871881419399657255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd3bbe322277bf74
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-7576080650124010486641 : Int) * (15998560144934367600380780141023871881419399657255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-121206381943882447126360379475444030911092207237959093613064261156230455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH3) = N3.frac (-121206381943882447126360379475444030911092207237959093613064261156230455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-121206381943882447126360379475444030911092207237959093613064261156230455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135441192078216181142282105659827505564160799023232864307298356193750570477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH3)) = N3.frac (135441192078216181142282105659827505564160799023232864307298356193750570477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135441192078216181142282105659827505564160799023232864307298356193750570477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135441192078216181142282105659827505564160799023232864307298356193750570477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH3)) = q11EdgeS003G026082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 2 3 q11EdgeS003G026082P08AtanH3 q11EdgeS003G026082P08AtanH2 q11EdgeS003G026082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_321ecbca6582e604 : q11EdgeS003G026082P08AtanH1 = N3.frac (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanH1_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 1 5 = q11EdgeS003G026082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH1 = N3.frac (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_321ecbca6582e604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH2 = N3.frac (135441192078216181142282105659827505564160799023232864307298356193750570477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_839141ceaa07a96f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7576080650124010486641 : Int) * (135441192078216181142282105659827505564160799023232864307298356193750570477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1026113394533503024609795100289329658426587352337582119658245235104093736436827334777824137497757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH2) = N3.frac (-1026113394533503024609795100289329658426587352337582119658245235104093736436827334777824137497757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1026113394533503024609795100289329658426587352337582119658245235104093736436827334777824137497757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH2)) = N3.frac (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH2)) = q11EdgeS003G026082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 1 4 q11EdgeS003G026082P08AtanH2 q11EdgeS003G026082P08AtanH1 q11EdgeS003G026082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4ed90fdaac213551 : q11EdgeS003G026082P08AtanH0 = N3.frac (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanH0_exact : hsum (-q11EdgeS003G026082P08AtanDown ^ 2) 0 6 = q11EdgeS003G026082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge8 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (-7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P08AtanH0 = N3.frac (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ed90fdaac213551
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P08AtanH1 = N3.frac (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_321ecbca6582e604
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-7576080650124010486641 : Int) * (819276668645949872648253971574409575146761479050298570070636283306242313216236129754506931058088489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2068968705475547143137600906857112122626001354651515774482332377111715485535361487386340066331097017294719613520043458483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH1) = N3.frac (-2068968705475547143137600906857112122626001354651515774482332377111715485535361487386340066331097017294719613520043458483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2068968705475547143137600906857112122626001354651515774482332377111715485535361487386340066331097017294719613520043458483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH1)) = N3.frac (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P08AtanDown ^ 2)) * q11EdgeS003G026082P08AtanH1)) = q11EdgeS003G026082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P08AtanDown ^ 2) 0 5 q11EdgeS003G026082P08AtanH1 q11EdgeS003G026082P08AtanH0 q11EdgeS003G026082P08AtanH1_exact hBridge33
theorem q11EdgeS003G026082P08AtanP0_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bba0011df9e96c0a : q11EdgeS003G026082P08AtanP1 = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP1_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP1 = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bba0011df9e96c0a
  have hBridge2 : q11EdgeS003G026082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP0 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7576080650124010486641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7576080650124010486641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP0 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 0 q11EdgeS003G026082P08AtanP0 q11EdgeS003G026082P08AtanP1 q11EdgeS003G026082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ea76ffa6668063dc : q11EdgeS003G026082P08AtanP2 = N3.frac (57396998017183449396491305794096937639462881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP2_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP2 = N3.frac (57396998017183449396491305794096937639462881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea76ffa6668063dc
  have hBridge2 : q11EdgeS003G026082P08AtanP1 = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bba0011df9e96c0a
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7576080650124010486641 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (57396998017183449396491305794096937639462881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP1 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (57396998017183449396491305794096937639462881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57396998017183449396491305794096937639462881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (57396998017183449396491305794096937639462881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP1 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 1 q11EdgeS003G026082P08AtanP1 q11EdgeS003G026082P08AtanP2 q11EdgeS003G026082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1fdf99c7be9e36b7 : q11EdgeS003G026082P08AtanP3 = N3.frac (434844286053189728128855391359720578064042913319150271678665872721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP3_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP3 = N3.frac (434844286053189728128855391359720578064042913319150271678665872721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fdf99c7be9e36b7
  have hBridge2 : q11EdgeS003G026082P08AtanP2 = N3.frac (57396998017183449396491305794096937639462881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea76ffa6668063dc
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57396998017183449396491305794096937639462881 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (434844286053189728128855391359720578064042913319150271678665872721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP2 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (434844286053189728128855391359720578064042913319150271678665872721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434844286053189728128855391359720578064042913319150271678665872721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (434844286053189728128855391359720578064042913319150271678665872721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP2 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 2 q11EdgeS003G026082P08AtanP2 q11EdgeS003G026082P08AtanP3 q11EdgeS003G026082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8acce781e8376642 : q11EdgeS003G026082P08AtanP4 = N3.frac (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP4_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP4 = N3.frac (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8acce781e8376642
  have hBridge2 : q11EdgeS003G026082P08AtanP3 = N3.frac (434844286053189728128855391359720578064042913319150271678665872721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1fdf99c7be9e36b7
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434844286053189728128855391359720578064042913319150271678665872721 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP3 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP3 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 3 q11EdgeS003G026082P08AtanP3 q11EdgeS003G026082P08AtanP4 q11EdgeS003G026082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_62f938844eb93f72 : q11EdgeS003G026082P08AtanP5 = N3.frac (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP5_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP5 = N3.frac (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62f938844eb93f72
  have hBridge2 : q11EdgeS003G026082P08AtanP4 = N3.frac (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8acce781e8376642
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3294415381384560821582296304524118104314645431938345439051598741872409663503770176820161 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP4 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP4 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 4 q11EdgeS003G026082P08AtanP4 q11EdgeS003G026082P08AtanP5 q11EdgeS003G026082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_554591f63f036754 : q11EdgeS003G026082P08AtanP6 = N3.frac (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanP6_exact : (q11EdgeS003G026082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P08AtanP6 = N3.frac (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_554591f63f036754
  have hBridge2 : q11EdgeS003G026082P08AtanP5 = N3.frac (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_62f938844eb93f72
  have hBridge3 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87040683879 : Int) * (87040683879 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7576080650124010486641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P08AtanDown ^ 2) = (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanDown) := pow_two q11EdgeS003G026082P08AtanDown
  have hBridge10 : (q11EdgeS003G026082P08AtanDown ^ 2) = N3.frac (7576080650124010486641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24958756624378483503780832415120161968767158584556408455612613441669059186032585304556713878750340783549969201 : Int) * (7576080650124010486641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P08AtanP5 * (q11EdgeS003G026082P08AtanDown ^ 2)) = N3.frac (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P08AtanP5 * (q11EdgeS003G026082P08AtanDown ^ 2)) = q11EdgeS003G026082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P08AtanDown ^ 2) 5 q11EdgeS003G026082P08AtanP5 q11EdgeS003G026082P08AtanP6 q11EdgeS003G026082P08AtanP5_exact hBridge19
def q11EdgeS003G026082P08AtanSeries : QI := ⟨((1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089 : Rat) / (5005 * 2 ^ 520)), ((1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082P08AtanShifted : QI := ⟨((530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961 : Rat) / (477313995361328125 * 2 ^ 520)), ((530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P08AtanPositive : QI := ⟨((2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P08AtanValue : QI := ⟨((1370892394825 : Rat) / 1099511627776), ((1370892394827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f5de457ada00a0db : q11EdgeS003G026082P08AtanSeries.lo = N3.frac (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_822d83661481cbcb : q11EdgeS003G026082P08AtanSeries.hi = N3.frac (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanSeries_exact : atser q11EdgeS003G026082P08AtanRatio = q11EdgeS003G026082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P08AtanRatio q11EdgeS003G026082P08AtanDown q11EdgeS003G026082P08AtanUp q11EdgeS003G026082P08AtanH0 q11EdgeS003G026082P08AtanP6 q11EdgeS003G026082P08AtanSeries
    q11EdgeS003G026082P08AtanDown_exact q11EdgeS003G026082P08AtanUp_exact q11EdgeS003G026082P08AtanH0_exact q11EdgeS003G026082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08AtanDown = N3.frac (87040683879) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P08AtanUp = N3.frac (10880085485) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G026082P08AtanH0 = N3.frac (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4ed90fdaac213551
  have hBridge7 : q11EdgeS003G026082P08AtanP6 = N3.frac (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_554591f63f036754
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87040683879 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87040683879 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (87040683879 : Int) * (992097234357984259874391280314302459494310728884599536665321519891037618990948498445027120946521968085528001595987741491277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (86352821752983485483384675677391276139236502351842502542396120234731615919887995215523328693887717888661369621718976481901413393023483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) = N3.frac (86352821752983485483384675677391276139236502351842502542396120234731615919887995215523328693887717888661369621718976481901413393023483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87040683879 : Int) * (189089553113108294704281624484558078307649893120176750912952765551054550443685417692259009098088326274046388401304681578156571943841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) = N3.frac (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat)) = N3.frac (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((86352821752983485483384675677391276139236502351842502542396120234731615919887995215523328693887717888661369621718976481901413393023483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) - ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat))) = N3.frac (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((86352821752983485483384675677391276139236502351842502542396120234731615919887995215523328693887717888661369621718976481901413393023483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (16458484017339439410448146664549006010991881654481441532819646312788140360253281633073990116296490910439481615019612980407081010130185022039239 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1357124025578906349354142170486459727454905372064960267211247912765557478507442575984870728610452504068113853994820449378978104054823387452794453021855795810119 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) + ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat))) = N3.frac (1357124025578906349354142170486459727454905372064960267211247912765557478507442575984870728610452504068113853994820449378978104054823387452794453021855795810119) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10880085485 : Int) * 1099511627776 - (87040683879 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G026082P08AtanUp - q11EdgeS003G026082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1357124025578906349354142170486459727454905372064960267211247912765557478507442575984870728610452504068113853994820449378978104054823387452794453021855795810119 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) + ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P08AtanUp - q11EdgeS003G026082P08AtanDown)) = N3.frac (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082P08AtanSeries.lo = N3.frac (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5de457ada00a0db
  have hBridge52 : q11EdgeS003G026082P08AtanSeries.hi = N3.frac (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_822d83661481cbcb
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) - ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat))) = q11EdgeS003G026082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanH0) + ((q11EdgeS003G026082P08AtanDown * q11EdgeS003G026082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P08AtanUp - q11EdgeS003G026082P08AtanDown)) = q11EdgeS003G026082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58d5e612f36d9371 : q11EdgeS003G026082P08AtanShifted.lo = N3.frac (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b54fe3b33c05877 : q11EdgeS003G026082P08AtanShifted.hi = N3.frac (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanShifted_exact : atanS q11EdgeS003G026082P08AtanReduced = q11EdgeS003G026082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P08AtanReduced q11EdgeS003G026082P08AtanRatio q11EdgeS003G026082P08AtanIndex q11EdgeS003G026082P08AtanSeries q11EdgeS003G026082P08AtanShifted
    q11EdgeS003G026082P08AtanIndex_exact q11EdgeS003G026082P08AtanRatio_exact q11EdgeS003G026082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P08AtanSeries.lo = N3.frac (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5de457ada00a0db
  have hBridge9 : q11EdgeS003G026082P08AtanSeries.hi = N3.frac (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_822d83661481cbcb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1357124025578893676321448819118113682381973669330331803462373962055577207379781729116793333583595037095724305696819410978134538952828474000416652779388825596089 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P08AtanSeries.lo) = N3.frac (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1357124025594530700848473711604524621590020169425232000915286093375607559090367561537663655539154636113946631310475383169240744202415104571069290889813778140999 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P08AtanSeries.hi) = N3.frac (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P08AtanShifted.lo = N3.frac (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58d5e612f36d9371
  have hBridge21 : q11EdgeS003G026082P08AtanShifted.hi = N3.frac (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b54fe3b33c05877
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P08AtanSeries.lo) = q11EdgeS003G026082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P08AtanSeries.hi) = q11EdgeS003G026082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a4db84a79b0e54ef : q11EdgeS003G026082P08AtanPositive.lo = N3.frac (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c98a5872aaa17bd0 : q11EdgeS003G026082P08AtanPositive.hi = N3.frac (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P08AtanPositive_exact : atanP q11EdgeS003G026082P08AtanMagnitude = q11EdgeS003G026082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P08AtanMagnitude q11EdgeS003G026082P08AtanReduced q11EdgeS003G026082P08AtanShifted q11EdgeS003G026082P08AtanPositive
    q11EdgeS003G026082P08AtanReduced_exact q11EdgeS003G026082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08AtanMagnitude = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (349599096514745081759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232200589127245081758 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P08AtanShifted.lo = N3.frac (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58d5e612f36d9371
  have hBridge24 : q11EdgeS003G026082P08AtanShifted.hi = N3.frac (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b54fe3b33c05877
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (530781815673458438954513057877612811368302506325692054119669298766814441380514706175870124730305604294364807868280966927119174957814737412453090572921638774333616244088424087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P08AtanShifted.hi) = N3.frac (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (530781815671967176083592570972003237924743726266420950212528027652727565914682461108836932516439859936388301004194190933889540359263846273887222799830939163891270337678489961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P08AtanShifted.lo) = N3.frac (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P08AtanPositive.lo = N3.frac (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4db84a79b0e54ef
  have hBridge46 : q11EdgeS003G026082P08AtanPositive.hi = N3.frac (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98a5872aaa17bd0
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P08AtanShifted.hi) = q11EdgeS003G026082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P08AtanShifted.lo) = q11EdgeS003G026082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P08AtanValue_exact : atanI q11EdgeS003G026082P08AtanArgument = q11EdgeS003G026082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P08AtanArgument q11EdgeS003G026082P08AtanMagnitude q11EdgeS003G026082P08AtanPositive q11EdgeS003G026082P08AtanValue
    q11EdgeS003G026082P08AtanMagnitude_exact q11EdgeS003G026082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08AtanArgument = N3.frac (349599096514745081759) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (349599096514745081759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349599096514745081759 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P08AtanPositive.lo = N3.frac (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a4db84a79b0e54ef
  have hBridge10 : q11EdgeS003G026082P08AtanPositive.hi = N3.frac (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c98a5872aaa17bd0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1370892394825 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1295852332655893429156077361782339833639930374188323796905137115741880617023228151443224917170903337861532654488114707201074594250060015723621325807058718230328577462766665728 rfl
  have hInt13 : (2042704070822152331042483456329653683846078917444522007867862070863476353528896588558419425014126323648599283909258265785128515648822162077225106313591132797164708170594466153 : Int) * 1099511627776 < ((1370892394825 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342479666596125576785524081479873542044498969856230130231250213990234348077311463275851764038211692792486130917729108339038642651155623499569602251423969769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P08AtanPositive.lo) = N3.frac (1370892394825) 1099511627776 := root129_rdn_cert (1370892394825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1370892394827 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1297181209058395372943230439363160475648777928622236054048576332792488352493798779317480648905144872485991633128207247563648795925438570528465324890083912579257458715938258943 rfl
  have hInt17 : (2042704070823643593921595603231523352319345704720104178653425488697785998630410770274113192053494766080171174179390616931628244174402272293491540271187910603723008717296813719 : Int) * 1099511627776 ≤ (1370892394827 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 341150790193623632998371003899052900035651415422317873087810996939626612606740835401596032303970158168027152277636567976464440975777068694725603168398775420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G026082P08AtanPositive.hi) = N3.frac (1370892394827) 1099511627776 := root129_rup_cert (1370892394827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P08AtanValue.lo = N3.frac (1370892394825) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P08AtanValue.hi = N3.frac (1370892394827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1370892394825 : Int) * 1099511627776 = (1370892394825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P08AtanPositive.lo) = q11EdgeS003G026082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1370892394827 : Int) * 1099511627776 = (1370892394827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P08AtanPositive.hi) = q11EdgeS003G026082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P08 : EV := ⟨⟨((-264868486397 : Rat) / 549755813888), ((-529736972775 : Rat) / 1099511627776)⟩, ⟨((152888195467 : Rat) / 1099511627776), ((152888195483 : Rat) / 1099511627776)⟩, ⟨((1370892394825 : Rat) / 1099511627776), ((1370892394827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P08AtU_exact : edge q11EdgeS003G026082P08U q11EdgeS003G026082Y = q11EdgeS003G026082P08 := by
  refine q11Edge082_exact q11EdgeS003G026082P08U q11EdgeS003G026082Y q11EdgeS003G026082P08LogArgument q11EdgeS003G026082P08AtanArgument q11EdgeS003G026082P08LogValue q11EdgeS003G026082P08AtanValue q11EdgeS003G026082P08
    q11EdgeS003G026082P08LogArgument_exact q11EdgeS003G026082P08AtanArgument_exact q11EdgeS003G026082P08LogValue_exact q11EdgeS003G026082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P08U = N3.frac (349599096514745081759) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (349599096514745081759 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349599096514745081759 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P08LogValue.lo = N3.frac (152888195467) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082P08LogValue.hi = N3.frac (152888195483) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (152888195467 : Int) * (1099511627776 : Int) = (152888195467 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) = N3.frac (152888195467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (152888195483 : Int) * (1099511627776 : Int) = (152888195483 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) = N3.frac (152888195483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P08AtanValue.lo = N3.frac (1370892394825) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P08AtanValue.hi = N3.frac (1370892394827) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((152888195467 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-946623432309 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) - (1 : Rat)) = N3.frac (-946623432309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12167050013504024222388715520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (349599096514745081759 : Int) * (-946623432309 : Int) * (12167050013504024222388715520000 : Int) = (-11411679195686667197340738177639 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) - (1 : Rat))) = N3.frac (-11411679195686667197340738177639) (12167050013504024222388715520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1370892394825 : Int) * (2205277814947604390307954688 : Int) = (1005879505883314557935546875 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.lo) = N3.frac (1005879505883314557935546875) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12167050013504024222388715520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-11411679195686667197340738177639 : Int) * 2205277814947604390307954688 + (1005879505883314557935546875 : Int) * 12167050013504024222388715520000) * (352844450391616702449272750080000 : Int) = (-169997975733583019453193907151531 : Int) * 12167050013504024222388715520000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.lo)) = N3.frac (-169997975733583019453193907151531) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((152888195483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-946623432293 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) - (1 : Rat)) = N3.frac (-946623432293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (349599096514745081759 : Int) * (-946623432293 : Int) * (352844450391616702449272750080000 : Int) = (-330938696669319763178645485843387 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) - (1 : Rat))) = N3.frac (-330938696669319763178645485843387) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1370892394827 : Int) * (2205277814947604390307954688 : Int) = (1005879505884782039277890625 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.hi) = N3.frac (1005879505884782039277890625) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330938696669319763178645485843387 : Int) * 2205277814947604390307954688 + (1005879505884782039277890625 : Int) * 352844450391616702449272750080000) * (352844450391616702449272750080000 : Int) = (-169997975727754636894182985843387 : Int) * 352844450391616702449272750080000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.hi)) = N3.frac (-169997975727754636894182985843387) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-529736972794 : Int) * 352844450391616702449272750080000 ≤ (-169997975733583019453193907151531 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160926323232085679869264022994944 rfl
  have hInt80 : (-169997975733583019453193907151531 : Int) * 1099511627776 < ((-529736972794 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191918127159531022580008727085055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.lo))) = N3.frac (-529736972794) 1099511627776 := root129_rdn_cert (-529736972794 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-529736972775 : Int)-1) * 352844450391616702449272750080000 < (-169997975727754636894182985843387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218100610942331499861207246962687 rfl
  have hInt84 : (-169997975727754636894182985843387 : Int) * 1099511627776 ≤ (-529736972775 : Int) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134743839449285202588065503117312 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.hi))) = N3.frac (-529736972775) 1099511627776 := root129_rup_cert (-529736972775 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P08.g.lo = N3.frac (-264868486397) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-529736972794 : Int) * 549755813888 = (-264868486397 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.lo))) = q11EdgeS003G026082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P08.g.hi = N3.frac (-529736972775) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-529736972775 : Int) * 1099511627776 = (-529736972775 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P08AtanValue.hi))) = q11EdgeS003G026082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P08.l.lo = N3.frac (152888195467) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (152888195467 : Int) * 1099511627776 = (152888195467 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.lo) = q11EdgeS003G026082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P08.l.hi = N3.frac (152888195483) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (152888195483 : Int) * 1099511627776 = (152888195483 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P08LogValue.hi) = q11EdgeS003G026082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P08.a.lo = N3.frac (1370892394825) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1370892394825 : Int) * 1099511627776 = (1370892394825 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P08AtanValue.lo = q11EdgeS003G026082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P08.a.hi = N3.frac (1370892394827) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1370892394827 : Int) * 1099511627776 = (1370892394827 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P08AtanValue.hi = q11EdgeS003G026082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P08_exact : edge (q11EdgeS003G026082X - pinnedEdge 8) q11EdgeS003G026082Y = q11EdgeS003G026082P08 := by
  rw [q11EdgeS003G026082P08U_exact]
  exact q11EdgeS003G026082P08AtU_exact

end Li2Lean.P0.Q11Data
end
