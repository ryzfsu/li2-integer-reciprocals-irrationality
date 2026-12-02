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
def q11EdgeS003G026082E2U : Rat := ((108916477878877928009 : Rat) / 320910158181156205000)
def q11EdgeS003G026082E2LogArgument : Rat := ((25645208690352997111182470927392986704081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082E2AtanArgument : Rat := ((108916477878877928009 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082E2U_exact : q11EdgeS003G026082X - 2 = q11EdgeS003G026082E2U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 1 - (2 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (108916477878877928009 : Int) * 320910158181156205000 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082X - (2 : Rat)) = N3.frac (108916477878877928009) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082E2U = N3.frac (108916477878877928009) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (108916477878877928009 : Int) * 320910158181156205000 = (108916477878877928009 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - (2 : Rat)) = q11EdgeS003G026082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082E2LogArgument_exact : q11EdgeS003G026082E2U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082E2LogArgument := by
  have hBridge1 : q11EdgeS003G026082E2U = N3.frac (108916477878877928009) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (108916477878877928009 : Int) * (108916477878877928009 : Int) * (102983329623854696771278350610002025000000 : Int) = (11862799153540105036026220927392986704081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082E2U * q11EdgeS003G026082E2U) = N3.frac (11862799153540105036026220927392986704081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2U ^ 2) = (q11EdgeS003G026082E2U * q11EdgeS003G026082E2U) := pow_two q11EdgeS003G026082E2U
  have hBridge8 : (q11EdgeS003G026082E2U ^ 2) = N3.frac (11862799153540105036026220927392986704081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11862799153540105036026220927392986704081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082E2U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082E2LogArgument = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 = (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082E2U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082E2AtanArgument_exact : q11EdgeS003G026082E2U / q11EdgeS003G026082Y = q11EdgeS003G026082E2AtanArgument := by
  have hBridge1 : q11EdgeS003G026082E2U = N3.frac (108916477878877928009) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (108916477878877928009 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (108916477878877928009 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082E2U / q11EdgeS003G026082Y) = N3.frac (108916477878877928009) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082E2AtanArgument = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (108916477878877928009 : Int) * 117398507387500000000 = (108916477878877928009 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082E2U / q11EdgeS003G026082Y) = q11EdgeS003G026082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082E2LogK : Int := -2
def q11EdgeS003G026082E2LogDown : Rat := ((1095214351867 : Rat) / 1099511627776)
def q11EdgeS003G026082E2LogUp : Rat := ((273803587967 : Rat) / 274877906944)
def q11EdgeS003G026082E2LogY : Rat := ((-4297275909 : Rat) / 2194725979643)
theorem q11EdgeS003G026082E2LogK_exact : logRed q11EdgeS003G026082E2LogArgument = q11EdgeS003G026082E2LogK := by
  have hBridge1 : q11EdgeS003G026082E2LogArgument = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44383729427456122932184782713480500209679 : Int) * 25645208690352997111182470927392986704081 + (11052565573288846318191815499305078048385 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082E2LogArgument.num = (25645208690352997111182470927392986704081 : Int) ∧ q11EdgeS003G026082E2LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (-44383729427456122932184782713480500209679) (11052565573288846318191815499305078048385) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 25645208690352997111182470927392986704081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25645208690352997111182470927392986704081 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25645208690352997111182470927392986704081 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25645208690352997111182470927392986704081 : Int) * 4 * (25745832405963674192819587652500506250000 : Int) = (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G026082E2LogArgument / pow2z (-2 : Int)) = N3.frac (25645208690352997111182470927392986704081) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (25745832405963674192819587652500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25745832405963674192819587652500506249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (25645208690352997111182470927392986704081 : Int) * 3 ≤ (4 : Int) * 25745832405963674192819587652500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26047703552795705437730937827823064887757 rfl
  have hBridge43 : (q11EdgeS003G026082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (25745832405963674192819587652500506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25745832405963674192819587652500506249999 rfl
  have hInt46 : (2 : Int) * 25745832405963674192819587652500506250000 ≤ (25645208690352997111182470927392986704081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25443961259131642947908237477177947612243 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (134 : Int) - 136 = -2 := rfl
  have he : (Nat.log2 q11EdgeS003G026082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25645208690352997111182470927392986704081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS003G026082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS003G026082E2LogDown_exact : rdn (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK) = q11EdgeS003G026082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS003G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G026082E2LogK]
  have hBridge9 : pow2z q11EdgeS003G026082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G026082E2LogArgument = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := rfl
  have hInt11 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25645208690352997111182470927392986704081 : Int) * 4 * (25745832405963674192819587652500506250000 : Int) = (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK) = N3.frac (25645208690352997111182470927392986704081) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (25745832405963674192819587652500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1095214351867 : Int) * 25745832405963674192819587652500506250000 ≤ (25645208690352997111182470927392986704081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11334345121605185440121144567292863403856 rfl
  have hInt19 : (25645208690352997111182470927392986704081 : Int) * 1099511627776 < ((1095214351867 : Int)+1) * 25745832405963674192819587652500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14411487284358488752698443085207642846143 rfl
  have hBridge20 : (rdn (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK)) = N3.frac (1095214351867) 1099511627776 := root129_rdn_cert (1095214351867 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS003G026082E2LogDown = N3.frac (1095214351867) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1095214351867 : Int) * 1099511627776 = (1095214351867 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK)) = q11EdgeS003G026082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS003G026082E2LogUp_exact : rup (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK) = q11EdgeS003G026082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS003G026082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS003G026082E2LogK]
  have hBridge16 : pow2z q11EdgeS003G026082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS003G026082E2LogArgument = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := rfl
  have hInt18 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25745832405963674192819587652500506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (25645208690352997111182470927392986704081 : Int) * 4 * (25745832405963674192819587652500506250000 : Int) = (25645208690352997111182470927392986704081 : Int) * 102983329623854696771278350610002025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK) = N3.frac (25645208690352997111182470927392986704081) (25745832405963674192819587652500506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (25745832405963674192819587652500506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1095214351868 : Int)-1) * 25745832405963674192819587652500506250000 < (25645208690352997111182470927392986704081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11334345121605185440121144567292863403855 rfl
  have hInt26 : (25645208690352997111182470927392986704081 : Int) * 1099511627776 ≤ (1095214351868 : Int) * 25745832405963674192819587652500506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14411487284358488752698443085207642846144 rfl
  have hBridge27 : (rup (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK)) = N3.frac (1095214351868) 1099511627776 := root129_rup_cert (1095214351868 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS003G026082E2LogUp = N3.frac (273803587967) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1095214351868 : Int) * 274877906944 = (273803587967 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS003G026082E2LogArgument / pow2z q11EdgeS003G026082E2LogK)) = q11EdgeS003G026082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS003G026082E2LogY_exact : logCoordinate q11EdgeS003G026082E2LogDown = q11EdgeS003G026082E2LogY := by
  have hBridge1 : q11EdgeS003G026082E2LogDown = N3.frac (1095214351867) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1095214351867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-4297275909 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082E2LogDown - (1 : Rat)) = N3.frac (-4297275909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1095214351867 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2194725979643 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082E2LogDown + (1 : Rat)) = N3.frac (2194725979643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-4297275909 : Int) * 1099511627776 * (2194725979643 : Int) = (-4297275909 : Int) * 1099511627776 * (2194725979643 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082E2LogDown - (1 : Rat)) / (q11EdgeS003G026082E2LogDown + (1 : Rat))) = N3.frac (-4297275909) (2194725979643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082E2LogDown = ((q11EdgeS003G026082E2LogDown - (1 : Rat)) / (q11EdgeS003G026082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082E2LogDown = N3.frac (-4297275909) (2194725979643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt23 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-4297275909 : Int) * 2194725979643 = (-4297275909 : Int) * 2194725979643 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082E2LogDown = q11EdgeS003G026082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082E2LogH0 : Rat := ((998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188 : Rat) / 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865)
def q11EdgeS003G026082E2LogH1 : Rat := ((207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249 : Rat) / 621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155)
def q11EdgeS003G026082E2LogH2 : Rat := ((8605453094735123674637682493138036110453668347931791422012998538084661290848 : Rat) / 43027147647526378863148100161968301044795838238695510163477395421090360841865)
def q11EdgeS003G026082E2LogH3 : Rat := ((255220290320116326522265894035379924715492354413895 : Rat) / 1786536705093527085271744304523660947481336430945277)
def q11EdgeS003G026082E2LogH4 : Rat := ((52985209582141329200468468 : Rat) / 476865390446272678990337451)
def q11EdgeS003G026082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082E2LogP1 : Rat := ((18466580238071776281 : Rat) / 4816822125719926050407449)
def q11EdgeS003G026082E2LogP2 : Rat := ((341014585689143061548548621590514190961 : Rat) / 23201775390825027081451224734073518798458914687601)
def q11EdgeS003G026082E2LogP3 : Rat := ((6297373208981363630274768164080438408064404242222904396041 : Rat) / 111758825058510074969215844576541041674794385035572753671369858236598339849)
def q11EdgeS003G026082E2LogP4 : Rat := ((116290947652737895754133690368529147215693198864457274855881439288324374103521 : Rat) / 538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201)
def q11EdgeS003G026082E2LogP5 : Rat := ((2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401 : Rat) / 2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249)
def q11EdgeS003G026082E2LogP6 : Rat := ((39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681 : Rat) / 12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801)
theorem q11EdgeS003G026082E2LogH6_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 6 0 = q11EdgeS003G026082E2LogH6 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082E2LogH5_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 5 1 = q11EdgeS003G026082E2LogH5 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4816822125719926050407449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH6)) = q11EdgeS003G026082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 5 0 q11EdgeS003G026082E2LogH6 q11EdgeS003G026082E2LogH5 q11EdgeS003G026082E2LogH6_exact hBridge32
theorem q11EdgeS003G026082E2LogH4_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 4 2 = q11EdgeS003G026082E2LogH4 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH4 = N3.frac (52985209582141329200468468) (476865390446272678990337451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52985043382919186554481939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (1 : Int) * (52985043382919186554481939 : Int) = (18466580238071776281 : Int) * 4816822125719926050407449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH5) = N3.frac (18466580238071776281) (52985043382919186554481939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52985043382919186554481939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (476865390446272678990337451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52985043382919186554481939 + (18466580238071776281 : Int) * 9) * (476865390446272678990337451 : Int) = (52985209582141329200468468 : Int) * 9 * 52985043382919186554481939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH5)) = N3.frac (52985209582141329200468468) (476865390446272678990337451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (476865390446272678990337451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (476865390446272678990337451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52985209582141329200468468 : Int) * 476865390446272678990337451 = (52985209582141329200468468 : Int) * 476865390446272678990337451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH5)) = q11EdgeS003G026082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 4 1 q11EdgeS003G026082E2LogH5 q11EdgeS003G026082E2LogH4 q11EdgeS003G026082E2LogH5_exact hBridge32
theorem q11EdgeS003G026082E2LogH3_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 3 3 = q11EdgeS003G026082E2LogH3 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH3 = N3.frac (255220290320116326522265894035379924715492354413895) (1786536705093527085271744304523660947481336430945277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH4 = N3.frac (52985209582141329200468468) (476865390446272678990337451) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (476865390446272678990337451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255219529299075297895963472074808706783048061563611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (52985209582141329200468468 : Int) * (255219529299075297895963472074808706783048061563611 : Int) = (108717291575518043203137224459704634898978612 : Int) * 4816822125719926050407449 * 476865390446272678990337451 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH4) = N3.frac (108717291575518043203137224459704634898978612) (255219529299075297895963472074808706783048061563611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255219529299075297895963472074808706783048061563611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1786536705093527085271744304523660947481336430945277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255219529299075297895963472074808706783048061563611 + (108717291575518043203137224459704634898978612 : Int) * 7) * (1786536705093527085271744304523660947481336430945277 : Int) = (255220290320116326522265894035379924715492354413895 : Int) * 7 * 255219529299075297895963472074808706783048061563611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH4)) = N3.frac (255220290320116326522265894035379924715492354413895) (1786536705093527085271744304523660947481336430945277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1786536705093527085271744304523660947481336430945277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1786536705093527085271744304523660947481336430945277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255220290320116326522265894035379924715492354413895 : Int) * 1786536705093527085271744304523660947481336430945277 = (255220290320116326522265894035379924715492354413895 : Int) * 1786536705093527085271744304523660947481336430945277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH4)) = q11EdgeS003G026082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 3 2 q11EdgeS003G026082E2LogH4 q11EdgeS003G026082E2LogH3 q11EdgeS003G026082E2LogH4_exact hBridge32
theorem q11EdgeS003G026082E2LogH2_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 2 4 = q11EdgeS003G026082E2LogH2 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH2 = N3.frac (8605453094735123674637682493138036110453668347931791422012998538084661290848) (43027147647526378863148100161968301044795838238695510163477395421090360841865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH3 = N3.frac (255220290320116326522265894035379924715492354413895) (1786536705093527085271744304523660947481336430945277) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1786536705093527085271744304523660947481336430945277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8605429529505275772629620032393660208959167647739102032695479084218072168373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (255220290320116326522265894035379924715492354413895 : Int) * (8605429529505275772629620032393660208959167647739102032695479084218072168373 : Int) = (4713045969580401612492148875180298900140038537877863503890773317824495 : Int) * 4816822125719926050407449 * 1786536705093527085271744304523660947481336430945277 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH3) = N3.frac (4713045969580401612492148875180298900140038537877863503890773317824495) (8605429529505275772629620032393660208959167647739102032695479084218072168373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8605429529505275772629620032393660208959167647739102032695479084218072168373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43027147647526378863148100161968301044795838238695510163477395421090360841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8605429529505275772629620032393660208959167647739102032695479084218072168373 + (4713045969580401612492148875180298900140038537877863503890773317824495 : Int) * 5) * (43027147647526378863148100161968301044795838238695510163477395421090360841865 : Int) = (8605453094735123674637682493138036110453668347931791422012998538084661290848 : Int) * 5 * 8605429529505275772629620032393660208959167647739102032695479084218072168373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH3)) = N3.frac (8605453094735123674637682493138036110453668347931791422012998538084661290848) (43027147647526378863148100161968301044795838238695510163477395421090360841865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43027147647526378863148100161968301044795838238695510163477395421090360841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43027147647526378863148100161968301044795838238695510163477395421090360841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8605453094735123674637682493138036110453668347931791422012998538084661290848 : Int) * 43027147647526378863148100161968301044795838238695510163477395421090360841865 = (8605453094735123674637682493138036110453668347931791422012998538084661290848 : Int) * 43027147647526378863148100161968301044795838238695510163477395421090360841865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH3)) = q11EdgeS003G026082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 2 3 q11EdgeS003G026082E2LogH3 q11EdgeS003G026082E2LogH2 q11EdgeS003G026082E2LogH3_exact hBridge32
theorem q11EdgeS003G026082E2LogH1_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 1 5 = q11EdgeS003G026082E2LogH1 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH1 = N3.frac (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249) (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH2 = N3.frac (8605453094735123674637682493138036110453668347931791422012998538084661290848) (43027147647526378863148100161968301044795838238695510163477395421090360841865) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43027147647526378863148100161968301044795838238695510163477395421090360841865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (8605453094735123674637682493138036110453668347931791422012998538084661290848 : Int) * (207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385 : Int) = (158913290058889244114010197195341975115250353380175397182505115012456891133219400912425728776288 : Int) * 4816822125719926050407449 * 43027147647526378863148100161968301044795838238695510163477395421090360841865 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH2) = N3.frac (158913290058889244114010197195341975115250353380175397182505115012456891133219400912425728776288) (207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385 + (158913290058889244114010197195341975115250353380175397182505115012456891133219400912425728776288 : Int) * 3) * (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 : Int) = (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249 : Int) * 3 * 207254116795223127695325942499471673877254239195354127665624320480927124197721329724011390517907052385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH2)) = N3.frac (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249) (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249 : Int) * 621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 = (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249 : Int) * 621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH2)) = q11EdgeS003G026082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 1 4 q11EdgeS003G026082E2LogH2 q11EdgeS003G026082E2LogH1 q11EdgeS003G026082E2LogH2_exact hBridge32
theorem q11EdgeS003G026082E2LogH0_exact : hsum (q11EdgeS003G026082E2LogY ^ 2) 0 6 = q11EdgeS003G026082E2LogH0 := by
  have hBridge1 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt2 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge6 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge8 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082E2LogH0 = N3.frac (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188) (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082E2LogH1 = N3.frac (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249) (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155) := rfl
  have hInt19 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18466580238071776281 : Int) * (207254593535093304363058284530063259903179584946414268191815867996272161568394729382214127795093381249 : Int) * (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) = (1275761193741584179260362311573409569889240563409027554878265367243640431376673510871387953946778235058724563405256118323 : Int) * 4816822125719926050407449 * 621762350385669383085977827498415021631762717586062382996872961442781372593163989172034171553721157155 := rfl
  have hBridge23 : ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH1) = N3.frac (1275761193741584179260362311573409569889240563409027554878265367243640431376673510871387953946778235058724563405256118323) (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 + (1275761193741584179260362311573409569889240563409027554878265367243640431376673510871387953946778235058724563405256118323 : Int) * 1) * (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) = (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188 : Int) * 1 * 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH1)) = N3.frac (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188) (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188 : Int) * 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 = (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188 : Int) * 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082E2LogY ^ 2) * q11EdgeS003G026082E2LogH1)) = q11EdgeS003G026082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 0 5 q11EdgeS003G026082E2LogH1 q11EdgeS003G026082E2LogH0 q11EdgeS003G026082E2LogH1_exact hBridge32
theorem q11EdgeS003G026082E2LogP0_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082E2LogP0 := by
  have hBridge1 : q11EdgeS003G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082E2LogP1_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082E2LogP1 := by
  have hBridge1 : q11EdgeS003G026082E2LogP1 = N3.frac (18466580238071776281) (4816822125719926050407449) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18466580238071776281 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 1 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP0 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18466580238071776281 : Int) * 4816822125719926050407449 = (18466580238071776281 : Int) * 4816822125719926050407449 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP0 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 0 q11EdgeS003G026082E2LogP0 q11EdgeS003G026082E2LogP1 q11EdgeS003G026082E2LogP0_exact hBridge19
theorem q11EdgeS003G026082E2LogP2_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082E2LogP2 := by
  have hBridge1 : q11EdgeS003G026082E2LogP2 = N3.frac (341014585689143061548548621590514190961) (23201775390825027081451224734073518798458914687601) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP1 = N3.frac (18466580238071776281) (4816822125719926050407449) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23201775390825027081451224734073518798458914687601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18466580238071776281 : Int) * (18466580238071776281 : Int) * (23201775390825027081451224734073518798458914687601 : Int) = (341014585689143061548548621590514190961 : Int) * 4816822125719926050407449 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP1 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (341014585689143061548548621590514190961) (23201775390825027081451224734073518798458914687601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23201775390825027081451224734073518798458914687601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23201775390825027081451224734073518798458914687601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (341014585689143061548548621590514190961 : Int) * 23201775390825027081451224734073518798458914687601 = (341014585689143061548548621590514190961 : Int) * 23201775390825027081451224734073518798458914687601 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP1 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 1 q11EdgeS003G026082E2LogP1 q11EdgeS003G026082E2LogP2 q11EdgeS003G026082E2LogP1_exact hBridge19
theorem q11EdgeS003G026082E2LogP3_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082E2LogP3 := by
  have hBridge1 : q11EdgeS003G026082E2LogP3 = N3.frac (6297373208981363630274768164080438408064404242222904396041) (111758825058510074969215844576541041674794385035572753671369858236598339849) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP2 = N3.frac (341014585689143061548548621590514190961) (23201775390825027081451224734073518798458914687601) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (23201775390825027081451224734073518798458914687601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111758825058510074969215844576541041674794385035572753671369858236598339849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (341014585689143061548548621590514190961 : Int) * (18466580238071776281 : Int) * (111758825058510074969215844576541041674794385035572753671369858236598339849 : Int) = (6297373208981363630274768164080438408064404242222904396041 : Int) * 23201775390825027081451224734073518798458914687601 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP2 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (6297373208981363630274768164080438408064404242222904396041) (111758825058510074969215844576541041674794385035572753671369858236598339849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111758825058510074969215844576541041674794385035572753671369858236598339849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111758825058510074969215844576541041674794385035572753671369858236598339849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6297373208981363630274768164080438408064404242222904396041 : Int) * 111758825058510074969215844576541041674794385035572753671369858236598339849 = (6297373208981363630274768164080438408064404242222904396041 : Int) * 111758825058510074969215844576541041674794385035572753671369858236598339849 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP2 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 2 q11EdgeS003G026082E2LogP2 q11EdgeS003G026082E2LogP3 q11EdgeS003G026082E2LogP2_exact hBridge19
theorem q11EdgeS003G026082E2LogP4_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082E2LogP4 := by
  have hBridge1 : q11EdgeS003G026082E2LogP4 = N3.frac (116290947652737895754133690368529147215693198864457274855881439288324374103521) (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP3 = N3.frac (6297373208981363630274768164080438408064404242222904396041) (111758825058510074969215844576541041674794385035572753671369858236598339849) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (111758825058510074969215844576541041674794385035572753671369858236598339849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6297373208981363630274768164080438408064404242222904396041 : Int) * (18466580238071776281 : Int) * (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 : Int) = (116290947652737895754133690368529147215693198864457274855881439288324374103521 : Int) * 111758825058510074969215844576541041674794385035572753671369858236598339849 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP3 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (116290947652737895754133690368529147215693198864457274855881439288324374103521) (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116290947652737895754133690368529147215693198864457274855881439288324374103521 : Int) * 538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 = (116290947652737895754133690368529147215693198864457274855881439288324374103521 : Int) * 538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP3 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 3 q11EdgeS003G026082E2LogP3 q11EdgeS003G026082E2LogP4 q11EdgeS003G026082E2LogP3_exact hBridge19
theorem q11EdgeS003G026082E2LogP5_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082E2LogP5 := by
  have hBridge1 : q11EdgeS003G026082E2LogP5 = N3.frac (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401) (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP4 = N3.frac (116290947652737895754133690368529147215693198864457274855881439288324374103521) (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116290947652737895754133690368529147215693198864457274855881439288324374103521 : Int) * (18466580238071776281 : Int) * (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 : Int) = (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401 : Int) * 538322381286293838169677772725900451629231790117802929001621611638771751162912544737691923423135201 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP4 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401) (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401 : Int) * 2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 = (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401 : Int) * 2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP4 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 4 q11EdgeS003G026082E2LogP4 q11EdgeS003G026082E2LogP5 q11EdgeS003G026082E2LogP4_exact hBridge19
theorem q11EdgeS003G026082E2LogP6_exact : (q11EdgeS003G026082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082E2LogP6 := by
  have hBridge1 : q11EdgeS003G026082E2LogP6 = N3.frac (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681) (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801) := rfl
  have hBridge2 : q11EdgeS003G026082E2LogP5 = N3.frac (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401) (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249) := rfl
  have hBridge3 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hInt4 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge8 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge10 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge9.trans hBridge8
  have hInt11 : (2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2147496115790689044063468518994488693771771291248634715100438651105317651642843075112801446385401 : Int) * (18466580238071776281 : Int) * (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 : Int) = (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681 : Int) * 2593003156950058424752247757772393342714928267046833825114632900826069854907028322639471224246395759030870165378719064512249 * 4816822125719926050407449 := rfl
  have hBridge15 : (q11EdgeS003G026082E2LogP5 * (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681) (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681 : Int) * 12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 = (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681 : Int) * 12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 := rfl
  have hBridge19 : (q11EdgeS003G026082E2LogP5 * (q11EdgeS003G026082E2LogY ^ 2)) = q11EdgeS003G026082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2LogY ^ 2) 5 q11EdgeS003G026082E2LogP5 q11EdgeS003G026082E2LogP6 q11EdgeS003G026082E2LogP5_exact hBridge19
def q11EdgeS003G026082E2LogPositive : QI := ⟨((-764276232527 : Rat) / 549755813888), ((-382138116263 : Rat) / 274877906944)⟩
theorem q11EdgeS003G026082E2LogPositive_exact : logPos q11EdgeS003G026082E2LogArgument q11EdgeS003G026082E2LogK = q11EdgeS003G026082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082E2LogArgument q11EdgeS003G026082E2LogK q11EdgeS003G026082E2LogDown q11EdgeS003G026082E2LogUp q11EdgeS003G026082E2LogY q11EdgeS003G026082E2LogH0 q11EdgeS003G026082E2LogP6 q11EdgeS003G026082E2LogPositive
    q11EdgeS003G026082E2LogDown_exact q11EdgeS003G026082E2LogUp_exact q11EdgeS003G026082E2LogY_exact q11EdgeS003G026082E2LogH0_exact q11EdgeS003G026082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2LogDown = N3.frac (1095214351867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082E2LogUp = N3.frac (273803587967) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082E2LogY = N3.frac (-4297275909) (2194725979643) := rfl
  have hBridge7 : q11EdgeS003G026082E2LogH0 = N3.frac (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188) (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865) := rfl
  have hBridge8 : q11EdgeS003G026082E2LogP6 = N3.frac (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681) (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1095214351867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1095214351866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2194725979643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194725979642 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-4297275909 : Int) * 1 < (0 : Int) * 2194725979643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4297275908 rfl
  have hBridge16 : q11EdgeS003G026082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G026082E2LogY) = N3.frac (4297275909) (2194725979643) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-4297275909) (2194725979643))
  have hInt18 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-4297275909 : Int) * (998307491186966235113794647104683010354817272053594431696688545083404137779637280889707292722816314005120072395370245093334188 : Int) * (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) = (-4290002731651979816950939610576110901479353805293010308186725679863172996991352037925605235079369560806381789756960477375010462578476892 : Int) * 2194725979643 * 998306215425772493529615386742371436945247382813031022669133666818036894139205904216196421334862367226885013670806839837215865 := rfl
  have hBridge22 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0) = N3.frac (-4290002731651979816950939610576110901479353805293010308186725679863172996991352037925605235079369560806381789756960477375010462578476892) (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4290002731651979816950939610576110901479353805293010308186725679863172996991352037925605235079369560806381789756960477375010462578476892 : Int) * (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) = (-8580005463303959633901879221152221802958707610586020616373451359726345993982704075851210470158739121612763579513920954750020925156953784 : Int) * 1 * 2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) = N3.frac (-8580005463303959633901879221152221802958707610586020616373451359726345993982704075851210470158739121612763579513920954750020925156953784) (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27412204253873017789621215013484444557626820814560152101795267159267637333968942364802369834932049944013379186690493033657890629656750088230360709143104890600043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4297275909 : Int) * (39656909333196237330158960004609073441574227667163265780422915425810239830385290405371785626836663181618402976473681 : Int) * (27412204253873017789621215013484444557626820814560152101795267159267637333968942364802369834932049944013379186690493033657890629656750088230360709143104890600043 : Int) = (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 2194725979643 * 12490034978458659461866376795416957279373288579422756058434771466153077910612600110967414745118849419197565806982438885947220304896517303302901342801 := rfl
  have hBridge32 : ((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) = N3.frac (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029) (27412204253873017789621215013484444557626820814560152101795267159267637333968942364802369834932049944013379186690493033657890629656750088230360709143104890600043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2194725979643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-4297275909 : Int) * (-4297275909 : Int) * (4816822125719926050407449 : Int) = (18466580238071776281 : Int) * 2194725979643 * 2194725979643 := rfl
  have hBridge37 : (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) = N3.frac (18466580238071776281) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G026082E2LogY ^ 2) = (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogY) := pow_two q11EdgeS003G026082E2LogY
  have hBridge39 : (q11EdgeS003G026082E2LogY ^ 2) = N3.frac (18466580238071776281) (4816822125719926050407449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4816822125719926050407449 - (18466580238071776281 : Int) * 1) * (4816822125719926050407449 : Int) = (4816803659139687978631168 : Int) * 1 * 4816822125719926050407449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2)) = N3.frac (4816803659139687978631168) (4816822125719926050407449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27412204253873017789621215013484444557626820814560152101795267159267637333968942364802369834932049944013379186690493033657890629656750088230360709143104890600043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4816822125719926050407449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27412099161831803811836392792946827893739678131831871997147698739622963751896454032041634734285615577792059152249804229429606943532441187771597174101730159230976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4816803659139687978631168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 4816822125719926050407449 * (27412099161831803811836392792946827893739678131831871997147698739622963751896454032041634734285615577792059152249804229429606943532441187771597174101730159230976 : Int) = (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 27412204253873017789621215013484444557626820814560152101795267159267637333968942364802369834932049944013379186690493033657890629656750088230360709143104890600043 * (4816803659139687978631168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))) = N3.frac (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029) (27412099161831803811836392792946827893739678131831871997147698739622963751896454032041634734285615577792059152249804229429606943532441187771597174101730159230976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27412099161831803811836392792946827893739678131831871997147698739622963751896454032041634734285615577792059152249804229429606943532441187771597174101730159230976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * (13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 : Int) = (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 1 * 27412099161831803811836392792946827893739678131831871997147698739622963751896454032041634734285615577792059152249804229429606943532441187771597174101730159230976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2)))) = N3.frac (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029) (13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS003G026082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS003G026082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS003G026082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS003G026082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((273803587967 : Int) * 1099511627776 - (1095214351867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1095214351867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1095214351867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1095214351867 : Int) = (1 : Int) * 1099511627776 * (1095214351867 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) / q11EdgeS003G026082E2LogDown) = N3.frac (1) (1095214351867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8580005463303959633901879221152221802958707610586020616373451359726345993982704075851210470158739121612763579513920954750020925156953784 : Int) * 13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 - (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195) * (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) = (-20664100855540513306790090244169115375164539553806646137223962795980734964245623626218340360508049237039148025308202081412696982596820059543886148891543011616021 : Int) * 2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 * 13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) = N3.frac (-20664100855540513306790090244169115375164539553806646137223962795980734964245623626218340360508049237039148025308202081412696982596820059543886148891543011616021) (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G026082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20664100855540513306790090244169115375164539553806646137223962795980734964245623626218340360508049237039148025308202081412696982596820059543886148891543011616021 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) * (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Int) = (-699606181244667254332306378278620550308365187326308524541804229659713434525753480334294309167199509638085444970864065307147853341911929159546167345028215558606210032267888748293 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogK : Rat) * L2.hi)) = N3.frac (-699606181244667254332306378278620550308365187326308524541804229659713434525753480334294309167199509638085444970864065307147853341911929159546167345028215558606210032267888748293) (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8580005463303959633901879221152221802958707610586020616373451359726345993982704075851210470158739121612763579513920954750020925156953784 : Int) * 13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 + (170416681102941444648338577968301100263288647589381972407975478290878820428626954646973018562517656568316054741854243133851029 : Int) * 2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195) * (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) = (-20664100855540513306790090244168984154320090288894266916518927204133532231986979802099586219389765260347417982553123912188403844001262456181734921124329946323691 : Int) * 2191008586634024334211828008501157466406639665597311352333664527565328785111785763344981314881466594660599228875976989071958587961786636195 * 13706049580915901905918196396473413946869839065915935998573849369811481875948227016020817367142807788896029576124902114714803471766220593885798587050865079615488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) = N3.frac (-20664100855540513306790090244168984154320090288894266916518927204133532231986979802099586219389765260347417982553123912188403844001262456181734921124329946323691) (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1095214351867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20664100855540513306790090244168984154320090288894266916518927204133532231986979802099586219389765260347417982553123912188403844001262456181734921124329946323691 : Int) * 1095214351867 + (1 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) * (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) = (-20664100850722434471667751819179300835080778265156546084008550979466589550014050452701810061834519020016165686574237815402412159847605354889081916228394008419051 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 * 1095214351867 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) / q11EdgeS003G026082E2LogDown)) = N3.frac (-20664100850722434471667751819179300835080778265156546084008550979466589550014050452701810061834519020016165686574237815402412159847605354889081916228394008419051) (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G026082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20664100850722434471667751819179300835080778265156546084008550979466589550014050452701810061834519020016165686574237815402412159847605354889081916228394008419051 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880) * (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Int) = (-699606181244207766527352231263783756503467805304029297400204079751908047397578370739160396952619577900246794104218831555520863252842048737622987441432945510418092536537568188667 : Int) * 5276829088652622233778505612642264369544888040377635359450932007377420522240067401168014686349980998724971386808087314165199336629994928646032456014583055651962880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) / q11EdgeS003G026082E2LogDown)) + ((q11EdgeS003G026082E2LogK : Rat) * L2.lo)) = N3.frac (-699606181244207766527352231263783756503467805304029297400204079751908047397578370739160396952619577900246794104218831555520863252842048737622987441432945510418092536537568188667) (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1528552465054 : Int) * 503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 ≤ (-699606181244667254332306378278620550308365187326308524541804229659713434525753480334294309167199509638085444970864065307147853341911929159546167345028215558606210032267888748293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9101076823079140575033342836532461920888002992487801930009656485051682921529195712273983558193893660582566598669676464764539856913990150113524339637442790992157469488428613632 rfl
  have hInt115 : (-699606181244667254332306378278620550308365187326308524541804229659713434525753480334294309167199509638085444970864065307147853341911929159546167345028215558606210032267888748293 : Int) * 1099511627776 < ((-1528552465054 : Int)+1) * 503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494136560568261328191990278974596571124393220340645453022509951762459276917344419664009155322533969529588807417909695384791366117473648766477400496958383897007842530511571386367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogK : Rat) * L2.hi))) = N3.frac (-1528552465054) 1099511627776 := root129_rdn_cert (-1528552465054 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1528552465052 : Int)-1) * 503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 < (-699606181244207766527352231263783756503467805304029297400204079751908047397578370739160396952619577900246794104218831555520863252842048737622987441432945510418092536537568188667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11075623800094053132824100424996496832758511711375017434207577359193426395539728087860589811405536903265259145497465823852082404955563461648724880656643294581645902150954385407 rfl
  have hInt119 : (-699606181244207766527352231263783756503467805304029297400204079751908047397578370739160396952619577900246794104218831555520863252842048737622987441432945510418092536537568188667 : Int) * 1099511627776 ≤ (-1528552465052 : Int) * 503237637391340468767023621811129033045281223333133254952519608247510959838873615376283138880727863190171374016579371849555905974387638916590924836595826688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492162013591246415634199521386132536212522711621758237518312030888317533443333887288422549069322326286906114871081906025703823569432075454942199955939183393418354097849045614592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) / q11EdgeS003G026082E2LogDown)) + ((q11EdgeS003G026082E2LogK : Rat) * L2.lo))) = N3.frac (-1528552465052) 1099511627776 := root129_rup_cert (-1528552465052 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G026082E2LogPositive.lo = N3.frac (-764276232527) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G026082E2LogPositive.hi = N3.frac (-382138116263) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1528552465054 : Int) * 549755813888 = (-764276232527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogK : Rat) * L2.hi))) = q11EdgeS003G026082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1528552465052 : Int) * 274877906944 = (-382138116263 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G026082E2LogY * q11EdgeS003G026082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS003G026082E2LogY) * q11EdgeS003G026082E2LogP6) / ((1 : Rat) - (q11EdgeS003G026082E2LogY ^ 2))))) + ((q11EdgeS003G026082E2LogUp - q11EdgeS003G026082E2LogDown) / q11EdgeS003G026082E2LogDown)) + ((q11EdgeS003G026082E2LogK : Rat) * L2.lo))) = q11EdgeS003G026082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G026082E2LogValue : QI := ⟨((-764276232527 : Rat) / 549755813888), ((-382138116263 : Rat) / 274877906944)⟩
theorem q11EdgeS003G026082E2LogValue_exact : logI q11EdgeS003G026082E2LogArgument = q11EdgeS003G026082E2LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082E2LogArgument q11EdgeS003G026082E2LogK q11EdgeS003G026082E2LogPositive q11EdgeS003G026082E2LogValue q11EdgeS003G026082E2LogK_exact q11EdgeS003G026082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2LogArgument = N3.frac (25645208690352997111182470927392986704081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (25645208690352997111182470927392986704081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25645208690352997111182470927392986704080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082E2LogPositive.lo = N3.frac (-764276232527) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G026082E2LogPositive.hi = N3.frac (-382138116263) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G026082E2LogValue.lo = N3.frac (-764276232527) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G026082E2LogValue.hi = N3.frac (-382138116263) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-764276232527 : Int) * 549755813888 = (-764276232527 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G026082E2LogPositive.lo = q11EdgeS003G026082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-382138116263 : Int) * 274877906944 = (-382138116263 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G026082E2LogPositive.hi = q11EdgeS003G026082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082E2AtanMagnitude : Rat := ((108916477878877928009 : Rat) / 117398507387500000000)
def q11EdgeS003G026082E2AtanReduced : Rat := ((108916477878877928009 : Rat) / 117398507387500000000)
def q11EdgeS003G026082E2AtanRatio : Rat := ((83470389353011712036 : Rat) / 796343463186633784027)
def q11EdgeS003G026082E2AtanDown : Rat := ((115247588397 : Rat) / 1099511627776)
def q11EdgeS003G026082E2AtanUp : Rat := ((57623794199 : Rat) / 549755813888)
def q11EdgeS003G026082E2AtanIndex : Nat := 3
theorem q11EdgeS003G026082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082E2AtanArgument = q11EdgeS003G026082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082E2AtanArgument = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (108916477878877928009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108916477878877928009 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082E2AtanMagnitude = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108916477878877928009 : Int) * 117398507387500000000 = (108916477878877928009 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082E2AtanArgument = q11EdgeS003G026082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082E2AtanMagnitude = q11EdgeS003G026082E2AtanReduced := by
  have hBridge1 : q11EdgeS003G026082E2AtanMagnitude = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (108916477878877928009 : Int) * 1 ≤ (1 : Int) * 117398507387500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8482029508622071991 rfl
  have hBridge6 : q11EdgeS003G026082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082E2AtanReduced = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (108916477878877928009 : Int) * 117398507387500000000 = (108916477878877928009 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082E2AtanMagnitude = q11EdgeS003G026082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082E2AtanIndex_exact : atIdx q11EdgeS003G026082E2AtanReduced = q11EdgeS003G026082E2AtanIndex := by
  have hBridge1 : q11EdgeS003G026082E2AtanReduced = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt12 : (1 : Int) * 117398507387500000000 ≤ (108916477878877928009 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 753933315643523424072 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt24 : (3 : Int) * 117398507387500000000 ≤ (108916477878877928009 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519136300868523424072 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt36 : (5 : Int) * 117398507387500000000 ≤ (108916477878877928009 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284339286093523424072 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS003G026082E2AtanIndex]
theorem q11EdgeS003G026082E2AtanRatio_exact : (q11EdgeS003G026082E2AtanReduced - (q11EdgeS003G026082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082E2AtanReduced * ((q11EdgeS003G026082E2AtanIndex : Rat) / 4)) = q11EdgeS003G026082E2AtanRatio := by
  have hBridge1 : q11EdgeS003G026082E2AtanReduced = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS003G026082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS003G026082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G026082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((108916477878877928009 : Int) * 4 - (3 : Int) * 117398507387500000000) * (117398507387500000000 : Int) = (20867597338252928009 : Int) * 117398507387500000000 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082E2AtanReduced - ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (20867597338252928009) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (469594029550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108916477878877928009 : Int) * (3 : Int) * (469594029550000000000 : Int) = (326749433636633784027 : Int) * 117398507387500000000 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082E2AtanReduced * ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (326749433636633784027) (469594029550000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (469594029550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (469594029550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 469594029550000000000 + (326749433636633784027 : Int) * 1) * (469594029550000000000 : Int) = (796343463186633784027 : Int) * 1 * 469594029550000000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082E2AtanReduced * ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (796343463186633784027) (469594029550000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (469594029550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (796343463186633784027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (796343463186633784027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (20867597338252928009 : Int) * 469594029550000000000 * (796343463186633784027 : Int) = (83470389353011712036 : Int) * 117398507387500000000 * (796343463186633784027 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082E2AtanReduced - ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082E2AtanReduced * ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (83470389353011712036) (796343463186633784027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082E2AtanRatio = N3.frac (83470389353011712036) (796343463186633784027) := rfl
  have hInt35 : (796343463186633784027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (796343463186633784027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (83470389353011712036 : Int) * 796343463186633784027 = (83470389353011712036 : Int) * 796343463186633784027 := rfl
  have hBridge38 : ((q11EdgeS003G026082E2AtanReduced - ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082E2AtanReduced * ((q11EdgeS003G026082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082E2AtanDown_exact : rdn q11EdgeS003G026082E2AtanRatio = q11EdgeS003G026082E2AtanDown := by
  have hBridge1 : q11EdgeS003G026082E2AtanRatio = N3.frac (83470389353011712036) (796343463186633784027) := rfl
  have hInt2 : 0 < (796343463186633784027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115247588397 : Int) * 796343463186633784027 ≤ (83470389353011712036 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 651714655176641977217 rfl
  have hInt4 : (83470389353011712036 : Int) * 1099511627776 < ((115247588397 : Int)+1) * 796343463186633784027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144628808009991806809 rfl
  have hBridge5 : (rdn q11EdgeS003G026082E2AtanRatio) = N3.frac (115247588397) 1099511627776 := root129_rdn_cert (115247588397 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115247588397 : Int) * 1099511627776 = (115247588397 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082E2AtanRatio) = q11EdgeS003G026082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082E2AtanUp_exact : rup q11EdgeS003G026082E2AtanRatio = q11EdgeS003G026082E2AtanUp := by
  have hBridge1 : q11EdgeS003G026082E2AtanRatio = N3.frac (83470389353011712036) (796343463186633784027) := rfl
  have hInt2 : 0 < (796343463186633784027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115247588398 : Int)-1) * 796343463186633784027 < (83470389353011712036 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 651714655176641977216 rfl
  have hInt4 : (83470389353011712036 : Int) * 1099511627776 ≤ (115247588398 : Int) * 796343463186633784027 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144628808009991806810 rfl
  have hBridge5 : (rup q11EdgeS003G026082E2AtanRatio) = N3.frac (115247588398) 1099511627776 := root129_rup_cert (115247588398 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082E2AtanUp = N3.frac (57623794199) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115247588398 : Int) * 549755813888 = (57623794199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082E2AtanRatio) = q11EdgeS003G026082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082E2AtanH0 : Rat := ((990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G026082E2AtanH1 : Rat := ((816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G026082E2AtanH2 : Rat := ((134988623044568152030525020603768945046723699056494709584900677231732739957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082E2AtanH3 : Rat := ((15940376672766196767598736937551471965867449298551 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082E2AtanH4 : Rat := ((13178645956079001960501455 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082E2AtanP1 : Rat := ((13282006631324329029609 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082E2AtanP2 : Rat := ((176411700154543450804890255994005115598692881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082E2AtanP3 : Rat := ((2343101371295845273890971620071639728348035655237999842163546513529 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082E2AtanP4 : Rat := ((31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082E2AtanP5 : Rat := ((413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082E2AtanP6 : Rat := ((5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082E2AtanH6_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 6 0 = q11EdgeS003G026082E2AtanH6 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082E2AtanH5_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 5 1 = q11EdgeS003G026082E2AtanH5 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13282006631324329029609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH6)) = q11EdgeS003G026082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 5 0 q11EdgeS003G026082E2AtanH6 q11EdgeS003G026082E2AtanH5 q11EdgeS003G026082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2182f15b7a06d2c3 : q11EdgeS003G026082E2AtanH4 = N3.frac (13178645956079001960501455) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanH4_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 4 2 = q11EdgeS003G026082E2AtanH4 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH4 = N3.frac (13178645956079001960501455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2182f15b7a06d2c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13282006631324329029609 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13282006631324329029609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH5) = N3.frac (-13282006631324329029609) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13282006631324329029609 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13178645956079001960501455 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH5)) = N3.frac (13178645956079001960501455) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13178645956079001960501455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13178645956079001960501455 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH5)) = q11EdgeS003G026082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 4 1 q11EdgeS003G026082E2AtanH5 q11EdgeS003G026082E2AtanH4 q11EdgeS003G026082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_59eef2f6ef3c46d1 : q11EdgeS003G026082E2AtanH3 = N3.frac (15940376672766196767598736937551471965867449298551) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanH3_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 3 3 = q11EdgeS003G026082E2AtanH3 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH3 = N3.frac (15940376672766196767598736937551471965867449298551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59eef2f6ef3c46d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH4 = N3.frac (13178645956079001960501455) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2182f15b7a06d2c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13282006631324329029609 : Int) * (13178645956079001960501455 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-19448762553390761805970888903948750049686953455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH4) = N3.frac (-19448762553390761805970888903948750049686953455) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-19448762553390761805970888903948750049686953455 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15940376672766196767598736937551471965867449298551 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH4)) = N3.frac (15940376672766196767598736937551471965867449298551) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15940376672766196767598736937551471965867449298551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15940376672766196767598736937551471965867449298551 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH4)) = q11EdgeS003G026082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 3 2 q11EdgeS003G026082E2AtanH4 q11EdgeS003G026082E2AtanH3 q11EdgeS003G026082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5822512d0402c8ca : q11EdgeS003G026082E2AtanH2 = N3.frac (134988623044568152030525020603768945046723699056494709584900677231732739957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanH2_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 2 4 = q11EdgeS003G026082E2AtanH2 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH2 = N3.frac (134988623044568152030525020603768945046723699056494709584900677231732739957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5822512d0402c8ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH3 = N3.frac (15940376672766196767598736937551471965867449298551) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59eef2f6ef3c46d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13282006631324329029609 : Int) * (15940376672766196767598736937551471965867449298551 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-211720188673488269477777390687156134398512200585590038092600053559796559 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH3) = N3.frac (-211720188673488269477777390687156134398512200585590038092600053559796559) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-211720188673488269477777390687156134398512200585590038092600053559796559 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134988623044568152030525020603768945046723699056494709584900677231732739957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH3)) = N3.frac (134988623044568152030525020603768945046723699056494709584900677231732739957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134988623044568152030525020603768945046723699056494709584900677231732739957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134988623044568152030525020603768945046723699056494709584900677231732739957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH3)) = q11EdgeS003G026082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 2 3 q11EdgeS003G026082E2AtanH3 q11EdgeS003G026082E2AtanH2 q11EdgeS003G026082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b4b44429af0dd097 : q11EdgeS003G026082E2AtanH1 = N3.frac (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanH1_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 1 5 = q11EdgeS003G026082E2AtanH1 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH1 = N3.frac (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b4b44429af0dd097
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH2 = N3.frac (134988623044568152030525020603768945046723699056494709584900677231732739957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5822512d0402c8ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13282006631324329029609 : Int) * (134988623044568152030525020603768945046723699056494709584900677231732739957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1792919786431294332921149321977197314581673888928264720802805930496978083573887454838888550386813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH2) = N3.frac (-1792919786431294332921149321977197314581673888928264720802805930496978083573887454838888550386813) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1792919786431294332921149321977197314581673888928264720802805930496978083573887454838888550386813 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH2)) = N3.frac (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH2)) = q11EdgeS003G026082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 1 4 q11EdgeS003G026082E2AtanH2 q11EdgeS003G026082E2AtanH1 q11EdgeS003G026082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9dc34607d48fe5aa : q11EdgeS003G026082E2AtanH0 = N3.frac (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanH0_exact : hsum (-q11EdgeS003G026082E2AtanDown ^ 2) 0 6 = q11EdgeS003G026082E2AtanH0 := by
  have hBridge1 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge8 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (-13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082E2AtanH0 = N3.frac (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9dc34607d48fe5aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082E2AtanH1 = N3.frac (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b4b44429af0dd097
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13282006631324329029609 : Int) * (816976249470256498723319908909345972178296219440526522267202601220063660174824949394323737819421321 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3617027987699475389172755551669169824593570117866247967888817797026761191648286481161784344868921005428182067237951631163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH1) = N3.frac (-3617027987699475389172755551669169824593570117866247967888817797026761191648286481161784344868921005428182067237951631163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3617027987699475389172755551669169824593570117866247967888817797026761191648286481161784344868921005428182067237951631163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH1)) = N3.frac (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082E2AtanDown ^ 2)) * q11EdgeS003G026082E2AtanH1)) = q11EdgeS003G026082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082E2AtanDown ^ 2) 0 5 q11EdgeS003G026082E2AtanH1 q11EdgeS003G026082E2AtanH0 q11EdgeS003G026082E2AtanH1_exact hBridge33
theorem q11EdgeS003G026082E2AtanP0_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082E2AtanP0 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6e3d4c5507261ae9 : q11EdgeS003G026082E2AtanP1 = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP1_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082E2AtanP1 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP1 = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e3d4c5507261ae9
  have hBridge2 : q11EdgeS003G026082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP0 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13282006631324329029609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13282006631324329029609 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP0 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 0 q11EdgeS003G026082E2AtanP0 q11EdgeS003G026082E2AtanP1 q11EdgeS003G026082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_be537d89167956a5 : q11EdgeS003G026082E2AtanP2 = N3.frac (176411700154543450804890255994005115598692881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP2_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082E2AtanP2 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP2 = N3.frac (176411700154543450804890255994005115598692881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be537d89167956a5
  have hBridge2 : q11EdgeS003G026082E2AtanP1 = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6e3d4c5507261ae9
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13282006631324329029609 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (176411700154543450804890255994005115598692881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP1 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (176411700154543450804890255994005115598692881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (176411700154543450804890255994005115598692881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (176411700154543450804890255994005115598692881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP1 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 1 q11EdgeS003G026082E2AtanP1 q11EdgeS003G026082E2AtanP2 q11EdgeS003G026082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7ff7a7ed1ec53c2b : q11EdgeS003G026082E2AtanP3 = N3.frac (2343101371295845273890971620071639728348035655237999842163546513529) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP3_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082E2AtanP3 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP3 = N3.frac (2343101371295845273890971620071639728348035655237999842163546513529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ff7a7ed1ec53c2b
  have hBridge2 : q11EdgeS003G026082E2AtanP2 = N3.frac (176411700154543450804890255994005115598692881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_be537d89167956a5
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (176411700154543450804890255994005115598692881 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2343101371295845273890971620071639728348035655237999842163546513529 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP2 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (2343101371295845273890971620071639728348035655237999842163546513529) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2343101371295845273890971620071639728348035655237999842163546513529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2343101371295845273890971620071639728348035655237999842163546513529 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP2 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 2 q11EdgeS003G026082E2AtanP2 q11EdgeS003G026082E2AtanP3 q11EdgeS003G026082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e9f0b78a1d1c23ee : q11EdgeS003G026082E2AtanP4 = N3.frac (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP4_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082E2AtanP4 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP4 = N3.frac (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9f0b78a1d1c23ee
  have hBridge2 : q11EdgeS003G026082E2AtanP3 = N3.frac (2343101371295845273890971620071639728348035655237999842163546513529) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ff7a7ed1ec53c2b
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2343101371295845273890971620071639728348035655237999842163546513529 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP3 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP3 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 3 q11EdgeS003G026082E2AtanP3 q11EdgeS003G026082E2AtanP4 q11EdgeS003G026082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c3aa5daefcfc803e : q11EdgeS003G026082E2AtanP5 = N3.frac (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP5_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082E2AtanP5 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP5 = N3.frac (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3aa5daefcfc803e
  have hBridge2 : q11EdgeS003G026082E2AtanP4 = N3.frac (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e9f0b78a1d1c23ee
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31121087951416545784597794933358799216165641788852114559477851145920107414605795760080161 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP4 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP4 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 4 q11EdgeS003G026082E2AtanP4 q11EdgeS003G026082E2AtanP5 q11EdgeS003G026082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4cc3f21a38ee240f : q11EdgeS003G026082E2AtanP6 = N3.frac (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanP6_exact : (q11EdgeS003G026082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082E2AtanP6 := by
  have hBridge1 : q11EdgeS003G026082E2AtanP6 = N3.frac (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cc3f21a38ee240f
  have hBridge2 : q11EdgeS003G026082E2AtanP5 = N3.frac (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3aa5daefcfc803e
  have hBridge3 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115247588397 : Int) * (115247588397 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13282006631324329029609 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082E2AtanDown ^ 2) = (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanDown) := pow_two q11EdgeS003G026082E2AtanDown
  have hBridge10 : (q11EdgeS003G026082E2AtanDown ^ 2) = N3.frac (13282006631324329029609) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (413350496544742239209802280004115096660407092806704959884541568006824967252911262633636527065681636197182487049 : Int) * (13282006631324329029609 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082E2AtanP5 * (q11EdgeS003G026082E2AtanDown ^ 2)) = N3.frac (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082E2AtanP5 * (q11EdgeS003G026082E2AtanDown ^ 2)) = q11EdgeS003G026082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082E2AtanDown ^ 2) 5 q11EdgeS003G026082E2AtanP5 q11EdgeS003G026082E2AtanP6 q11EdgeS003G026082E2AtanP5_exact hBridge19
def q11EdgeS003G026082E2AtanSeries : QI := ⟨((1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947 : Rat) / (5005 * 2 ^ 520)), ((1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082E2AtanShifted : QI := ⟨((1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082E2AtanPositive : QI := ⟨((1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Rat) / (477313995361328125 * 2 ^ 520)), ((1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082E2AtanValue : QI := ⟨((411182620069 : Rat) / 549755813888), ((205591310035 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2bea571abeac2af8 : q11EdgeS003G026082E2AtanSeries.lo = N3.frac (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4eef6264d61e0f7b : q11EdgeS003G026082E2AtanSeries.hi = N3.frac (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanSeries_exact : atser q11EdgeS003G026082E2AtanRatio = q11EdgeS003G026082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082E2AtanRatio q11EdgeS003G026082E2AtanDown q11EdgeS003G026082E2AtanUp q11EdgeS003G026082E2AtanH0 q11EdgeS003G026082E2AtanP6 q11EdgeS003G026082E2AtanSeries
    q11EdgeS003G026082E2AtanDown_exact q11EdgeS003G026082E2AtanUp_exact q11EdgeS003G026082E2AtanH0_exact q11EdgeS003G026082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2AtanDown = N3.frac (115247588397) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082E2AtanUp = N3.frac (57623794199) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G026082E2AtanH0 = N3.frac (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9dc34607d48fe5aa
  have hBridge7 : q11EdgeS003G026082E2AtanP6 = N3.frac (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4cc3f21a38ee240f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115247588397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115247588397 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G026082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (115247588397 : Int) * (990549175075760331628356125669490401792343160121384804471915034471122573284835573451251676667984144097394539142269833318597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (114158403616119117991325007544891035886506115583847620503429588839084000908466198410933313977087965066658862927183819174611463621519009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) = N3.frac (114158403616119117991325007544891035886506115583847620503429588839084000908466198410933313977087965066658862927183819174611463621519009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115247588397 : Int) * (5490124036168470574803136641107524345565223315644704747467969524509907307741002066272792788420348741011936805775853186923491380033841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) = N3.frac (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat)) = N3.frac (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((114158403616119117991325007544891035886506115583847620503429588839084000908466198410933313977087965066658862927183819174611463621519009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) - ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat))) = N3.frac (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((114158403616119117991325007544891035886506115583847620503429588839084000908466198410933313977087965066658862927183819174611463621519009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (632723555168820237753917890918909075997357648998808543428780379702057600551157418014133339199538259523340846255830460328059237296317611498942877 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1794117541547931470923150659441817847764617098647841992373587779574375990506444702896207475912691300660066415911515168530756701832871727037457032078085951102237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) + ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat))) = N3.frac (1794117541547931470923150659441817847764617098647841992373587779574375990506444702896207475912691300660066415911515168530756701832871727037457032078085951102237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57623794199 : Int) * 1099511627776 - (115247588397 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G026082E2AtanUp - q11EdgeS003G026082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1794117541547931470923150659441817847764617098647841992373587779574375990506444702896207475912691300660066415911515168530756701832871727037457032078085951102237 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) + ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G026082E2AtanUp - q11EdgeS003G026082E2AtanDown)) = N3.frac (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G026082E2AtanSeries.lo = N3.frac (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bea571abeac2af8
  have hBridge52 : q11EdgeS003G026082E2AtanSeries.hi = N3.frac (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eef6264d61e0f7b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) - ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat))) = q11EdgeS003G026082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanH0) + ((q11EdgeS003G026082E2AtanDown * q11EdgeS003G026082E2AtanP6) / (13 : Rat))) + (q11EdgeS003G026082E2AtanUp - q11EdgeS003G026082E2AtanDown)) = q11EdgeS003G026082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_abe8b7aea5735ff5 : q11EdgeS003G026082E2AtanShifted.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_194beef1157e9183 : q11EdgeS003G026082E2AtanShifted.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanShifted_exact : atanS q11EdgeS003G026082E2AtanReduced = q11EdgeS003G026082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082E2AtanReduced q11EdgeS003G026082E2AtanRatio q11EdgeS003G026082E2AtanIndex q11EdgeS003G026082E2AtanSeries q11EdgeS003G026082E2AtanShifted
    q11EdgeS003G026082E2AtanIndex_exact q11EdgeS003G026082E2AtanRatio_exact q11EdgeS003G026082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082E2AtanSeries.lo = N3.frac (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bea571abeac2af8
  have hBridge9 : q11EdgeS003G026082E2AtanSeries.hi = N3.frac (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eef6264d61e0f7b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1794117541547444273785670667858747330988609538659324026983858696995935829614074118543783084700820417988882771451682196079139712378419121424738867517231765086947 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS003G026082E2AtanSeries.lo) = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1794117541563555822417482200559882741899731896008113726077625960184426071089369688449000402841393432705899193227170102321019341980463444155731869946043933433117 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS003G026082E2AtanSeries.hi) = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082E2AtanShifted.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abe8b7aea5735ff5
  have hBridge21 : q11EdgeS003G026082E2AtanShifted.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194beef1157e9183
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS003G026082E2AtanSeries.lo) = q11EdgeS003G026082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS003G026082E2AtanSeries.hi) = q11EdgeS003G026082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_27073309e0f03888 : q11EdgeS003G026082E2AtanPositive.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_230346c76bc8d82e : q11EdgeS003G026082E2AtanPositive.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082E2AtanPositive_exact : atanP q11EdgeS003G026082E2AtanMagnitude = q11EdgeS003G026082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082E2AtanMagnitude q11EdgeS003G026082E2AtanReduced q11EdgeS003G026082E2AtanShifted q11EdgeS003G026082E2AtanPositive
    q11EdgeS003G026082E2AtanReduced_exact q11EdgeS003G026082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2AtanMagnitude = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hInt5 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (108916477878877928009 : Int) * 1 ≤ (1 : Int) * 117398507387500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8482029508622071991 rfl
  have hBridge8 : q11EdgeS003G026082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082E2AtanShifted.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abe8b7aea5735ff5
  have hBridge10 : q11EdgeS003G026082E2AtanShifted.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_194beef1157e9183
  have hBridge11 : q11EdgeS003G026082E2AtanPositive.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27073309e0f03888
  have hBridge12 : q11EdgeS003G026082E2AtanPositive.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_230346c76bc8d82e
  have hInt13 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS003G026082E2AtanShifted.lo = q11EdgeS003G026082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS003G026082E2AtanShifted.hi = q11EdgeS003G026082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS003G026082E2AtanValue_exact : atanI q11EdgeS003G026082E2AtanArgument = q11EdgeS003G026082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082E2AtanArgument q11EdgeS003G026082E2AtanMagnitude q11EdgeS003G026082E2AtanPositive q11EdgeS003G026082E2AtanValue
    q11EdgeS003G026082E2AtanMagnitude_exact q11EdgeS003G026082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2AtanArgument = N3.frac (108916477878877928009) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (108916477878877928009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108916477878877928009 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082E2AtanPositive.lo = N3.frac (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27073309e0f03888
  have hBridge10 : q11EdgeS003G026082E2AtanPositive.hi = N3.frac (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_230346c76bc8d82e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (822365240138 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1550344990967889830059840937468131195258784411577997604370845008927267559809783259583197292784127414625837405450212763067971015704452252695769984382868129350197710005706162176 rfl
  have hInt13 : (1225368840088964672025643275922154612756994064346101545081350303641831629187850937461594437638044065962314122834564547302413858232329087649854983814414452180625266076595105651 : Int) * 1099511627776 < ((822365240138 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87987008284129175881760505794082180425644932466556322765542320804847405290756355135879388424987616028181379955631052472142221196763386527420943675614558649802289994293837823 rfl
  have hBridge14 : (rdn q11EdgeS003G026082E2AtanPositive.lo) = N3.frac (822365240138) 1099511627776 := root129_rdn_cert (822365240138 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((822365240140 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1601431315332276878815911789037361135988272955519480579915979443608647876876338870821933302841777422653217196795714729104842320407941054680613797495219842828616121613302104063 rfl
  have hInt17 : (1225368840090501189040050499513540669821323646951319563195438745970008019193182474203979266201450595292324835198403047922846741840317588586194448021470636877520003940688744589 : Int) * 1099511627776 ≤ (822365240140 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36900683919742127125689654224852239696156388525073347220407886123467088224200743897143378367337608000801588610129086435270916493274584542577130563262845171383878386697895936 rfl
  have hBridge18 : (rup q11EdgeS003G026082E2AtanPositive.hi) = N3.frac (822365240140) 1099511627776 := root129_rup_cert (822365240140 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082E2AtanValue.lo = N3.frac (411182620069) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G026082E2AtanValue.hi = N3.frac (205591310035) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (822365240138 : Int) * 549755813888 = (411182620069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082E2AtanPositive.lo) = q11EdgeS003G026082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (822365240140 : Int) * 274877906944 = (205591310035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082E2AtanPositive.hi) = q11EdgeS003G026082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082E2 : EV := ⟨⟨((-82930342671 : Rat) / 274877906944), ((-165860685341 : Rat) / 549755813888)⟩, ⟨((-764276232527 : Rat) / 1099511627776), ((-382138116263 : Rat) / 549755813888)⟩, ⟨((411182620069 : Rat) / 549755813888), ((205591310035 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G026082E2AtU_exact : edge q11EdgeS003G026082E2U q11EdgeS003G026082Y = q11EdgeS003G026082E2 := by
  refine q11Edge082_exact q11EdgeS003G026082E2U q11EdgeS003G026082Y q11EdgeS003G026082E2LogArgument q11EdgeS003G026082E2AtanArgument q11EdgeS003G026082E2LogValue q11EdgeS003G026082E2AtanValue q11EdgeS003G026082E2
    q11EdgeS003G026082E2LogArgument_exact q11EdgeS003G026082E2AtanArgument_exact q11EdgeS003G026082E2LogValue_exact q11EdgeS003G026082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082E2U = N3.frac (108916477878877928009) (320910158181156205000) := rfl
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
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (108916477878877928009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108916477878877928009 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082E2LogValue.lo = N3.frac (-764276232527) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G026082E2LogValue.hi = N3.frac (-382138116263) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-764276232527 : Int) * (1099511627776 : Int) = (-764276232527 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) = N3.frac (-764276232527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-382138116263 : Int) * (549755813888 : Int) = (-382138116263 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) = N3.frac (-382138116263) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082E2AtanValue.lo = N3.frac (411182620069) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G026082E2AtanValue.hi = N3.frac (205591310035) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-764276232527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1863787860303 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1863787860303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12167050013504024222388715520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (108916477878877928009 : Int) * (-1863787860303 : Int) * (12167050013504024222388715520000 : Int) = (-6999903767503893980773385618163 : Int) * 320910158181156205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) - (1 : Rat))) = N3.frac (-6999903767503893980773385618163) (12167050013504024222388715520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (411182620069 : Int) * (1102638907473802195153977344 : Int) = (301701411623638139123359375 : Int) * 64182031636231241 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.lo) = N3.frac (301701411623638139123359375) (1102638907473802195153977344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12167050013504024222388715520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1102638907473802195153977344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (352844450391616702449272750080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6999903767503893980773385618163 : Int) * 1102638907473802195153977344 + (301701411623638139123359375 : Int) * 12167050013504024222388715520000) * (352844450391616702449272750080000 : Int) = (-106452757538048720922953182926727 : Int) * 12167050013504024222388715520000 * 1102638907473802195153977344 := rfl
  have hBridge57 : ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.lo)) = N3.frac (-106452757538048720922953182926727) (352844450391616702449272750080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-382138116263 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-931893930151 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) - (1 : Rat)) = N3.frac (-931893930151) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (108916477878877928009 : Int) * (-931893930151 : Int) * (176422225195808351224636375040000 : Int) = (-101498604628752004482274652499359 : Int) * 320910158181156205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) - (1 : Rat))) = N3.frac (-101498604628752004482274652499359) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (205591310035 : Int) * (551319453736901097576988672 : Int) = (150850705812185939897265625 : Int) * 64182031636231241 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.hi) = N3.frac (150850705812185939897265625) (551319453736901097576988672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (551319453736901097576988672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-101498604628752004482274652499359 : Int) * 551319453736901097576988672 + (150850705812185939897265625 : Int) * 176422225195808351224636375040000) * (176422225195808351224636375040000 : Int) = (-53226378768852503715149652499359 : Int) * 176422225195808351224636375040000 * 551319453736901097576988672 := rfl
  have hBridge77 : ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.hi)) = N3.frac (-53226378768852503715149652499359) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (352844450391616702449272750080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-331721370684 : Int) * 352844450391616702449272750080000 ≤ (-106452757538048720922953182926727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245929722429933394701875148750848 rfl
  have hInt80 : (-106452757538048720922953182926727 : Int) * 1099511627776 < ((-331721370684 : Int)+1) * 352844450391616702449272750080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106914727961683307747397601329151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.lo))) = N3.frac (-331721370684) 1099511627776 := root129_rdn_cert (-331721370684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (176422225195808351224636375040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-331721370682 : Int)-1) * 176422225195808351224636375040000 < (-53226378768852503715149652499359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135501126917378115518288065724415 rfl
  have hInt84 : (-53226378768852503715149652499359 : Int) * 1099511627776 ≤ (-331721370682 : Int) * 176422225195808351224636375040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40921098278430235706348309315584 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.hi))) = N3.frac (-331721370682) 1099511627776 := root129_rup_cert (-331721370682 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082E2.g.lo = N3.frac (-82930342671) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-331721370684 : Int) * 274877906944 = (-82930342671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.lo))) = q11EdgeS003G026082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082E2.g.hi = N3.frac (-165860685341) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-331721370682 : Int) * 549755813888 = (-165860685341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082E2AtanValue.hi))) = q11EdgeS003G026082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082E2.l.lo = N3.frac (-764276232527) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-764276232527 : Int) * 1099511627776 = (-764276232527 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.lo) = q11EdgeS003G026082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082E2.l.hi = N3.frac (-382138116263) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-382138116263 : Int) * 549755813888 = (-382138116263 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082E2LogValue.hi) = q11EdgeS003G026082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082E2.a.lo = N3.frac (411182620069) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411182620069 : Int) * 549755813888 = (411182620069 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G026082E2AtanValue.lo = q11EdgeS003G026082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082E2.a.hi = N3.frac (205591310035) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205591310035 : Int) * 274877906944 = (205591310035 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G026082E2AtanValue.hi = q11EdgeS003G026082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082E2_exact : edge (q11EdgeS003G026082X - 2) q11EdgeS003G026082Y = q11EdgeS003G026082E2 := by
  rw [q11EdgeS003G026082E2U_exact]
  exact q11EdgeS003G026082E2AtU_exact

end Li2Lean.P0.Q11Data
end
