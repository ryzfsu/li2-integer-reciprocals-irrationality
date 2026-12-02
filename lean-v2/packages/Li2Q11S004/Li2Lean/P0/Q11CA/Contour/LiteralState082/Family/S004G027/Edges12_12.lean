/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G027.Coordinates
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
def q11EdgeS004G027082F03U : Rat := ((33161000502228530770101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082F03LogArgument : Rat := ((1128057891280764327803658141494286956115550201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082F03AtanArgument : Rat := ((33161000502228530770101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082F03U_exact : q11EdgeS004G027082X + frequencyEdge 3 = q11EdgeS004G027082F03U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 2 + (7 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (33161000502228530770101 : Int) * 6083348409525503245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G027082X + frequencyEdge 3) = N3.frac (33161000502228530770101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082F03U = N3.frac (33161000502228530770101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33161000502228530770101 : Int) * 6083348409525503245000 = (33161000502228530770101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X + frequencyEdge 3) = q11EdgeS004G027082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082F03LogArgument_exact : q11EdgeS004G027082F03U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082F03LogArgument := by
  have hBridge1 : q11EdgeS004G027082F03U = N3.frac (33161000502228530770101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33161000502228530770101 : Int) * (33161000502228530770101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (1099651954308800869968135641494286956115550201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082F03U * q11EdgeS004G027082F03U) = N3.frac (1099651954308800869968135641494286956115550201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03U ^ 2) = (q11EdgeS004G027082F03U * q11EdgeS004G027082F03U) := pow_two q11EdgeS004G027082F03U
  have hBridge8 : (q11EdgeS004G027082F03U ^ 2) = N3.frac (1099651954308800869968135641494286956115550201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt10 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065944407030000000 : Int) * (1065944407030000000 : Int) * (1480285114867058797602653122820221201 : Int) = (1136237478878538313420900000000000000 : Int) * 1216669681905100649 * 1216669681905100649 := rfl
  have hBridge14 : (q11EdgeS004G027082Y * q11EdgeS004G027082Y) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G027082Y ^ 2) = (q11EdgeS004G027082Y * q11EdgeS004G027082Y) := pow_two q11EdgeS004G027082Y
  have hBridge16 : (q11EdgeS004G027082Y ^ 2) = N3.frac (1136237478878538313420900000000000000) (1480285114867058797602653122820221201) := hBridge15.trans hBridge14
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1480285114867058797602653122820221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1099651954308800869968135641494286956115550201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082F03U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082F03LogArgument = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 = (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082F03U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082F03AtanArgument_exact : q11EdgeS004G027082F03U / q11EdgeS004G027082Y = q11EdgeS004G027082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G027082F03U = N3.frac (33161000502228530770101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33161000502228530770101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (33161000502228530770101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082F03U / q11EdgeS004G027082Y) = N3.frac (33161000502228530770101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082F03AtanArgument = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33161000502228530770101 : Int) * 5329722035150000000000 = (33161000502228530770101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082F03U / q11EdgeS004G027082Y) = q11EdgeS004G027082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082F03LogK : Int := 5
def q11EdgeS004G027082F03LogDown : Rat := ((130919961361 : Rat) / 137438953472)
def q11EdgeS004G027082F03LogUp : Rat := ((1047359690889 : Rat) / 1099511627776)
def q11EdgeS004G027082F03LogY : Rat := ((-6518992111 : Rat) / 268358914833)
theorem q11EdgeS004G027082F03LogK_exact : logRed q11EdgeS004G027082F03LogArgument = q11EdgeS004G027082F03LogK := by
  have hBridge1 : q11EdgeS004G027082F03LogArgument = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (15716608326339997835615646730841750296489801 : Int) * 1128057891280764327803658141494286956115550201 + (-479076466246545368148610206784317849387777684 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082F03LogArgument.num = (1128057891280764327803658141494286956115550201 : Int) ∧ q11EdgeS004G027082F03LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (15716608326339997835615646730841750296489801) (-479076466246545368148610206784317849387777684) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1128057891280764327803658141494286956115550201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1128057891280764327803658141494286956115550201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1128057891280764327803658141494286956115550201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1184228091893647038082122498256176960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1128057891280764327803658141494286956115550201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082F03LogArgument / pow2z (5 : Int)) = N3.frac (1128057891280764327803658141494286956115550201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1184228091893647038082122498256176960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184228091893647038082122498256176960799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1128057891280764327803658141494286956115550201 : Int) * 3 ≤ (4 : Int) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352738693732295168917515568541846974853349397 rfl
  have hBridge42 : (q11EdgeS004G027082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1184228091893647038082122498256176960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184228091893647038082122498256176960799999999 rfl
  have hInt45 : (2 : Int) * 1184228091893647038082122498256176960800000000 ≤ (1128057891280764327803658141494286956115550201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1015717490054998907246729427970506946746650603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G027082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1128057891280764327803658141494286956115550201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G027082F03LogDown_exact : rdn (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK) = q11EdgeS004G027082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogArgument = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184228091893647038082122498256176960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1128057891280764327803658141494286956115550201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK) = N3.frac (1128057891280764327803658141494286956115550201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1184228091893647038082122498256176960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047359690888 : Int) * 1184228091893647038082122498256176960800000000 ≤ (1128057891280764327803658141494286956115550201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059003124166033949278559422937586256953982976 rfl
  have hInt18 : (1128057891280764327803658141494286956115550201 : Int) * 1099511627776 < ((1047359690888 : Int)+1) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125224967727613088803563075318590703846017023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK)) = N3.frac (1047359690888) 1099511627776 := root129_rdn_cert (1047359690888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F03LogDown = N3.frac (130919961361) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047359690888 : Int) * 137438953472 = (130919961361 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK)) = q11EdgeS004G027082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F03LogUp_exact : rup (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK) = q11EdgeS004G027082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G027082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogArgument = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1184228091893647038082122498256176960800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1128057891280764327803658141494286956115550201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (1128057891280764327803658141494286956115550201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK) = N3.frac (1128057891280764327803658141494286956115550201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1184228091893647038082122498256176960800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047359690889 : Int)-1) * 1184228091893647038082122498256176960800000000 < (1128057891280764327803658141494286956115550201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1059003124166033949278559422937586256953982975 rfl
  have hInt18 : (1128057891280764327803658141494286956115550201 : Int) * 1099511627776 ≤ (1047359690889 : Int) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125224967727613088803563075318590703846017024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK)) = N3.frac (1047359690889) 1099511627776 := root129_rup_cert (1047359690889 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F03LogUp = N3.frac (1047359690889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047359690889 : Int) * 1099511627776 = (1047359690889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082F03LogArgument / pow2z q11EdgeS004G027082F03LogK)) = q11EdgeS004G027082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F03LogY_exact : logCoordinate q11EdgeS004G027082F03LogDown = q11EdgeS004G027082F03LogY := by
  have hBridge1 : q11EdgeS004G027082F03LogDown = N3.frac (130919961361) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((130919961361 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-6518992111 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082F03LogDown - (1 : Rat)) = N3.frac (-6518992111) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((130919961361 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (268358914833 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082F03LogDown + (1 : Rat)) = N3.frac (268358914833) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6518992111 : Int) * 137438953472 * (268358914833 : Int) = (-6518992111 : Int) * 137438953472 * (268358914833 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082F03LogDown - (1 : Rat)) / (q11EdgeS004G027082F03LogDown + (1 : Rat))) = N3.frac (-6518992111) (268358914833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082F03LogDown = ((q11EdgeS004G027082F03LogDown - (1 : Rat)) / (q11EdgeS004G027082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082F03LogDown = N3.frac (-6518992111) (268358914833) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt23 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6518992111 : Int) * 268358914833 = (-6518992111 : Int) * 268358914833 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082F03LogDown = q11EdgeS004G027082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082F03LogH0 : Rat := ((248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556 : Rat) / 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955)
def q11EdgeS004G027082F03LogH1 : Rat := ((1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681 : Rat) / 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595)
def q11EdgeS004G027082F03LogH2 : Rat := ((9590665292063163338203127753963878901604861879257645122154646439000096 : Rat) / 47933113224769869762876461605557515544119787025918886642995821498017355)
def q11EdgeS004G027082F03LogH3 : Rat := ((19025449103372887773669107124032268768787075325 : Rat) / 133117017495421006187992327742094100056328552239)
def q11EdgeS004G027082F03LogH4 : Rat := ((29354224229521790508284 : Rat) / 264060526291266273865593)
def q11EdgeS004G027082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F03LogP1 : Rat := ((42497258143280236321 : Rat) / 72016507170345347417889)
def q11EdgeS004G027082F03LogP2 : Rat := ((1806016949696598358998241756201607615041 : Rat) / 5186377305016402838493207574367302599597216321)
def q11EdgeS004G027082F03LogP3 : Rat := ((76750768522395897536985083586761694483218463981187674104161 : Rat) / 373504778374830153996439960562785835408725613188978337477889518166369)
def q11EdgeS004G027082F03LogP4 : Rat := ((3261697222591405487478071819558301729133665626838183220719645334434520049431681 : Rat) / 26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041)
def q11EdgeS004G027082F03LogP5 : Rat := ((138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601 : Rat) / 1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449)
def q11EdgeS004G027082F03LogP6 : Rat := ((5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921 : Rat) / 139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161)
theorem q11EdgeS004G027082F03LogH6_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 6 0 = q11EdgeS004G027082F03LogH6 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082F03LogH5_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 5 1 = q11EdgeS004G027082F03LogH5 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72016507170345347417889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH6)) = q11EdgeS004G027082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 5 0 q11EdgeS004G027082F03LogH6 q11EdgeS004G027082F03LogH5 q11EdgeS004G027082F03LogH6_exact hBridge32
theorem q11EdgeS004G027082F03LogH4_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 4 2 = q11EdgeS004G027082F03LogH4 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH4 = N3.frac (29354224229521790508284) (264060526291266273865593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (792181578873798821596779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (1 : Int) * (792181578873798821596779 : Int) = (42497258143280236321 : Int) * 72016507170345347417889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH5) = N3.frac (42497258143280236321) (792181578873798821596779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (792181578873798821596779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (264060526291266273865593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 792181578873798821596779 + (42497258143280236321 : Int) * 9) * (264060526291266273865593 : Int) = (29354224229521790508284 : Int) * 9 * 792181578873798821596779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH5)) = N3.frac (29354224229521790508284) (264060526291266273865593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (264060526291266273865593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (264060526291266273865593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29354224229521790508284 : Int) * 264060526291266273865593 = (29354224229521790508284 : Int) * 264060526291266273865593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH5)) = q11EdgeS004G027082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 4 1 q11EdgeS004G027082F03LogH5 q11EdgeS004G027082F03LogH4 q11EdgeS004G027082F03LogH5_exact hBridge32
theorem q11EdgeS004G027082F03LogH3_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 3 3 = q11EdgeS004G027082F03LogH3 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH3 = N3.frac (19025449103372887773669107124032268768787075325) (133117017495421006187992327742094100056328552239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH4 = N3.frac (29354224229521790508284) (264060526291266273865593) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (264060526291266273865593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19016716785060143741141761106013442865189793177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (29354224229521790508284 : Int) * (19016716785060143741141761106013442865189793177 : Int) = (1247474044677718932478002574117986228183164 : Int) * 72016507170345347417889 * 264060526291266273865593 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH4) = N3.frac (1247474044677718932478002574117986228183164) (19016716785060143741141761106013442865189793177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19016716785060143741141761106013442865189793177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (133117017495421006187992327742094100056328552239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19016716785060143741141761106013442865189793177 + (1247474044677718932478002574117986228183164 : Int) * 7) * (133117017495421006187992327742094100056328552239 : Int) = (19025449103372887773669107124032268768787075325 : Int) * 7 * 19016716785060143741141761106013442865189793177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH4)) = N3.frac (19025449103372887773669107124032268768787075325) (133117017495421006187992327742094100056328552239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (133117017495421006187992327742094100056328552239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (133117017495421006187992327742094100056328552239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19025449103372887773669107124032268768787075325 : Int) * 133117017495421006187992327742094100056328552239 = (19025449103372887773669107124032268768787075325 : Int) * 133117017495421006187992327742094100056328552239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH4)) = q11EdgeS004G027082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 3 2 q11EdgeS004G027082F03LogH4 q11EdgeS004G027082F03LogH3 q11EdgeS004G027082F03LogH4_exact hBridge32
theorem q11EdgeS004G027082F03LogH2_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 2 4 = q11EdgeS004G027082F03LogH2 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH2 = N3.frac (9590665292063163338203127753963878901604861879257645122154646439000096) (47933113224769869762876461605557515544119787025918886642995821498017355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH3 = N3.frac (19025449103372887773669107124032268768787075325) (133117017495421006187992327742094100056328552239) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133117017495421006187992327742094100056328552239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9586622644953973952575292321111503108823957405183777328599164299603471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (19025449103372887773669107124032268768787075325 : Int) * (9586622644953973952575292321111503108823957405183777328599164299603471 : Int) = (808529421837877125567086570475158556180894814773558711096427879325 : Int) * 72016507170345347417889 * 133117017495421006187992327742094100056328552239 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH3) = N3.frac (808529421837877125567086570475158556180894814773558711096427879325) (9586622644953973952575292321111503108823957405183777328599164299603471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9586622644953973952575292321111503108823957405183777328599164299603471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47933113224769869762876461605557515544119787025918886642995821498017355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9586622644953973952575292321111503108823957405183777328599164299603471 + (808529421837877125567086570475158556180894814773558711096427879325 : Int) * 5) * (47933113224769869762876461605557515544119787025918886642995821498017355 : Int) = (9590665292063163338203127753963878901604861879257645122154646439000096 : Int) * 5 * 9586622644953973952575292321111503108823957405183777328599164299603471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH3)) = N3.frac (9590665292063163338203127753963878901604861879257645122154646439000096) (47933113224769869762876461605557515544119787025918886642995821498017355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47933113224769869762876461605557515544119787025918886642995821498017355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47933113224769869762876461605557515544119787025918886642995821498017355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9590665292063163338203127753963878901604861879257645122154646439000096 : Int) * 47933113224769869762876461605557515544119787025918886642995821498017355 = (9590665292063163338203127753963878901604861879257645122154646439000096 : Int) * 47933113224769869762876461605557515544119787025918886642995821498017355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH3)) = q11EdgeS004G027082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 2 3 q11EdgeS004G027082F03LogH3 q11EdgeS004G027082F03LogH2 q11EdgeS004G027082F03LogH3_exact hBridge32
theorem q11EdgeS004G027082F03LogH1_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 1 5 = q11EdgeS004G027082F03LogH1 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH1 = N3.frac (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681) (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH2 = N3.frac (9590665292063163338203127753963878901604861879257645122154646439000096) (47933113224769869762876461605557515544119787025918886642995821498017355) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47933113224769869762876461605557515544119787025918886642995821498017355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (9590665292063163338203127753963878901604861879257645122154646439000096 : Int) * (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) = (407576978682606394202182105323730876451556942856947509451247086765238996224902865821686816 : Int) * 72016507170345347417889 * 47933113224769869762876461605557515544119787025918886642995821498017355 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH2) = N3.frac (407576978682606394202182105323730876451556942856947509451247086765238996224902865821686816) (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 + (407576978682606394202182105323730876451556942856947509451247086765238996224902865821686816 : Int) * 3) * (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) = (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681 : Int) * 3 * 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH2)) = N3.frac (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681) (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681 : Int) * 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 = (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681 : Int) * 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH2)) = q11EdgeS004G027082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 1 4 q11EdgeS004G027082F03LogH2 q11EdgeS004G027082F03LogH1 q11EdgeS004G027082F03LogH2_exact hBridge32
theorem q11EdgeS004G027082F03LogH0_exact : hsum (q11EdgeS004G027082F03LogY ^ 2) 0 6 = q11EdgeS004G027082F03LogH0 := by
  have hBridge1 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt2 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge6 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge8 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F03LogH0 = N3.frac (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556) (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F03LogH1 = N3.frac (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681) (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595) := rfl
  have hInt19 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (42497258143280236321 : Int) * (1151066041061554181148106931985229975128206633241657022532931080224006334150788902693208174681 : Int) * (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) = (48917150686956476301607209282611174758979004888084473517878178102645882155341724075816089473594665327942728788601 : Int) * 72016507170345347417889 * 3451975392248614724261714249639718732755265228896400225070439499411723285463691999482159463595 := rfl
  have hBridge23 : ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH1) = N3.frac (48917150686956476301607209282611174758979004888084473517878178102645882155341724075816089473594665327942728788601) (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 + (48917150686956476301607209282611174758979004888084473517878178102645882155341724075816089473594665327942728788601 : Int) * 1) * (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) = (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556 : Int) * 1 * 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH1)) = N3.frac (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556) (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556 : Int) * 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 = (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556 : Int) * 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F03LogY ^ 2) * q11EdgeS004G027082F03LogH1)) = q11EdgeS004G027082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 0 5 q11EdgeS004G027082F03LogH1 q11EdgeS004G027082F03LogH0 q11EdgeS004G027082F03LogH1_exact hBridge32
theorem q11EdgeS004G027082F03LogP0_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F03LogP0 := by
  have hBridge1 : q11EdgeS004G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082F03LogP1_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F03LogP1 := by
  have hBridge1 : q11EdgeS004G027082F03LogP1 = N3.frac (42497258143280236321) (72016507170345347417889) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (42497258143280236321 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 1 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP0 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42497258143280236321 : Int) * 72016507170345347417889 = (42497258143280236321 : Int) * 72016507170345347417889 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP0 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 0 q11EdgeS004G027082F03LogP0 q11EdgeS004G027082F03LogP1 q11EdgeS004G027082F03LogP0_exact hBridge19
theorem q11EdgeS004G027082F03LogP2_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F03LogP2 := by
  have hBridge1 : q11EdgeS004G027082F03LogP2 = N3.frac (1806016949696598358998241756201607615041) (5186377305016402838493207574367302599597216321) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP1 = N3.frac (42497258143280236321) (72016507170345347417889) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5186377305016402838493207574367302599597216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42497258143280236321 : Int) * (42497258143280236321 : Int) * (5186377305016402838493207574367302599597216321 : Int) = (1806016949696598358998241756201607615041 : Int) * 72016507170345347417889 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP1 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (1806016949696598358998241756201607615041) (5186377305016402838493207574367302599597216321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5186377305016402838493207574367302599597216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5186377305016402838493207574367302599597216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1806016949696598358998241756201607615041 : Int) * 5186377305016402838493207574367302599597216321 = (1806016949696598358998241756201607615041 : Int) * 5186377305016402838493207574367302599597216321 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP1 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 1 q11EdgeS004G027082F03LogP1 q11EdgeS004G027082F03LogP2 q11EdgeS004G027082F03LogP1_exact hBridge19
theorem q11EdgeS004G027082F03LogP3_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F03LogP3 := by
  have hBridge1 : q11EdgeS004G027082F03LogP3 = N3.frac (76750768522395897536985083586761694483218463981187674104161) (373504778374830153996439960562785835408725613188978337477889518166369) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP2 = N3.frac (1806016949696598358998241756201607615041) (5186377305016402838493207574367302599597216321) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (5186377305016402838493207574367302599597216321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (373504778374830153996439960562785835408725613188978337477889518166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1806016949696598358998241756201607615041 : Int) * (42497258143280236321 : Int) * (373504778374830153996439960562785835408725613188978337477889518166369 : Int) = (76750768522395897536985083586761694483218463981187674104161 : Int) * 5186377305016402838493207574367302599597216321 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP2 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (76750768522395897536985083586761694483218463981187674104161) (373504778374830153996439960562785835408725613188978337477889518166369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (373504778374830153996439960562785835408725613188978337477889518166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (373504778374830153996439960562785835408725613188978337477889518166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76750768522395897536985083586761694483218463981187674104161 : Int) * 373504778374830153996439960562785835408725613188978337477889518166369 = (76750768522395897536985083586761694483218463981187674104161 : Int) * 373504778374830153996439960562785835408725613188978337477889518166369 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP2 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 2 q11EdgeS004G027082F03LogP2 q11EdgeS004G027082F03LogP3 q11EdgeS004G027082F03LogP2_exact hBridge19
theorem q11EdgeS004G027082F03LogP4_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F03LogP4 := by
  have hBridge1 : q11EdgeS004G027082F03LogP4 = N3.frac (3261697222591405487478071819558301729133665626838183220719645334434520049431681) (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP3 = N3.frac (76750768522395897536985083586761694483218463981187674104161) (373504778374830153996439960562785835408725613188978337477889518166369) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (373504778374830153996439960562785835408725613188978337477889518166369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76750768522395897536985083586761694483218463981187674104161 : Int) * (42497258143280236321 : Int) * (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 : Int) = (3261697222591405487478071819558301729133665626838183220719645334434520049431681 : Int) * 373504778374830153996439960562785835408725613188978337477889518166369 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP3 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (3261697222591405487478071819558301729133665626838183220719645334434520049431681) (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3261697222591405487478071819558301729133665626838183220719645334434520049431681 : Int) * 26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 = (3261697222591405487478071819558301729133665626838183220719645334434520049431681 : Int) * 26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP3 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 3 q11EdgeS004G027082F03LogP3 q11EdgeS004G027082F03LogP4 q11EdgeS004G027082F03LogP3_exact hBridge19
theorem q11EdgeS004G027082F03LogP5_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F03LogP5 := by
  have hBridge1 : q11EdgeS004G027082F03LogP5 = N3.frac (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601) (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP4 = N3.frac (3261697222591405487478071819558301729133665626838183220719645334434520049431681) (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3261697222591405487478071819558301729133665626838183220719645334434520049431681 : Int) * (42497258143280236321 : Int) * (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 : Int) = (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601 : Int) * 26898509549989205643597773373815990125365703082309612143406022073338103523093703892068775041 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP4 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601) (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601 : Int) * 1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 = (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601 : Int) * 1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP4 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 4 q11EdgeS004G027082F03LogP4 q11EdgeS004G027082F03LogP5 q11EdgeS004G027082F03LogP4_exact hBridge19
theorem q11EdgeS004G027082F03LogP6_exact : (q11EdgeS004G027082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F03LogP6 := by
  have hBridge1 : q11EdgeS004G027082F03LogP6 = N3.frac (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921) (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161) := rfl
  have hBridge2 : q11EdgeS004G027082F03LogP5 = N3.frac (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601) (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449) := rfl
  have hBridge3 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hInt4 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge8 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge10 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge9.trans hBridge8
  have hInt11 : (1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138613188853687136444417305727692931236563446217168538192563205336967769851954012413481855424285601 : Int) * (42497258143280236321 : Int) * (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 : Int) = (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921 : Int) * 1937136705878400432472914890308293060562805503051656250046833529853902146705840239167604428393412644976812560108449 * 72016507170345347417889 := rfl
  have hBridge15 : (q11EdgeS004G027082F03LogP5 * (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921) (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921 : Int) * 139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 = (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921 : Int) * 139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 := rfl
  have hBridge19 : (q11EdgeS004G027082F03LogP5 * (q11EdgeS004G027082F03LogY ^ 2)) = q11EdgeS004G027082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03LogY ^ 2) 5 q11EdgeS004G027082F03LogP5 q11EdgeS004G027082F03LogP6 q11EdgeS004G027082F03LogP5_exact hBridge19
def q11EdgeS004G027082F03LogPositive : QI := ⟨((117412112423 : Rat) / 34359738368), ((1878593798769 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082F03LogPositive_exact : logPos q11EdgeS004G027082F03LogArgument q11EdgeS004G027082F03LogK = q11EdgeS004G027082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082F03LogArgument q11EdgeS004G027082F03LogK q11EdgeS004G027082F03LogDown q11EdgeS004G027082F03LogUp q11EdgeS004G027082F03LogY q11EdgeS004G027082F03LogH0 q11EdgeS004G027082F03LogP6 q11EdgeS004G027082F03LogPositive
    q11EdgeS004G027082F03LogDown_exact q11EdgeS004G027082F03LogUp_exact q11EdgeS004G027082F03LogY_exact q11EdgeS004G027082F03LogH0_exact q11EdgeS004G027082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03LogDown = N3.frac (130919961361) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G027082F03LogUp = N3.frac (1047359690889) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082F03LogY = N3.frac (-6518992111) (268358914833) := rfl
  have hBridge7 : q11EdgeS004G027082F03LogH0 = N3.frac (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556) (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955) := rfl
  have hBridge8 : q11EdgeS004G027082F03LogP6 = N3.frac (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921) (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (130919961361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130919961360 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (268358914833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268358914832 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6518992111 : Int) * 1 < (0 : Int) * 268358914833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6518992110 rfl
  have hBridge16 : q11EdgeS004G027082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082F03LogY) = N3.frac (6518992111) (268358914833) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6518992111) (268358914833))
  have hInt18 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6518992111 : Int) * (248648127738415011976992351465513553946985685229850636562861514509353421376071505750585051066628217437352221276039556 : Int) * (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) = (-1620935183141647734721983652711022146743972594243325521461622368671986989661468910159955081537881484844091767226828218887942716 : Int) * 268358914833 * 248599210587728055500690744256230942772226706224962552089343636331250775493916164026509234977154622772024278547250955 := rfl
  have hBridge22 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0) = N3.frac (-1620935183141647734721983652711022146743972594243325521461622368671986989661468910159955081537881484844091767226828218887942716) (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1620935183141647734721983652711022146743972594243325521461622368671986989661468910159955081537881484844091767226828218887942716 : Int) * (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) = (-3241870366283295469443967305422044293487945188486651042923244737343973979322937820319910163075762969688183534453656437775885432 : Int) * 1 * 66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) = N3.frac (-3241870366283295469443967305422044293487945188486651042923244737343973979322937820319910163075762969688183534453656437775885432) (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37437630325543889226006625719707273388929137057222534762432119040662632054347188043072256910051209704884572800490405576516250893949852927427283740113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6518992111 : Int) * (5890680468778396944923300903128527489342445868956148726958293858228666518493101971619251170512412463019254633877513921 : Int) * (37437630325543889226006625719707273388929137057222534762432119040662632054347188043072256910051209704884572800490405576516250893949852927427283740113 : Int) = (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 268358914833 * 139505819468830991052789884865659052770779755425463521189465708934258455495575207966664035142950639719784713072395797469990326467962644161 := rfl
  have hBridge32 : ((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) = N3.frac (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231) (37437630325543889226006625719707273388929137057222534762432119040662632054347188043072256910051209704884572800490405576516250893949852927427283740113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (268358914833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6518992111 : Int) * (-6518992111 : Int) * (72016507170345347417889 : Int) = (42497258143280236321 : Int) * 268358914833 * 268358914833 := rfl
  have hBridge37 : (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) = N3.frac (42497258143280236321) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082F03LogY ^ 2) = (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogY) := pow_two q11EdgeS004G027082F03LogY
  have hBridge39 : (q11EdgeS004G027082F03LogY ^ 2) = N3.frac (42497258143280236321) (72016507170345347417889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72016507170345347417889 - (42497258143280236321 : Int) * 1) * (72016507170345347417889 : Int) = (71974009912202067181568 : Int) * 1 * 72016507170345347417889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2)) = N3.frac (71974009912202067181568) (72016507170345347417889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (37437630325543889226006625719707273388929137057222534762432119040662632054347188043072256910051209704884572800490405576516250893949852927427283740113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72016507170345347417889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37415538214960769068309624907254377180598666205016667897346753969779931953807900027178607345540476523778878597721574916823619873388340799019109318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (71974009912202067181568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 72016507170345347417889 * (37415538214960769068309624907254377180598666205016667897346753969779931953807900027178607345540476523778878597721574916823619873388340799019109318656 : Int) = (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 37437630325543889226006625719707273388929137057222534762432119040662632054347188043072256910051209704884572800490405576516250893949852927427283740113 * (71974009912202067181568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))) = N3.frac (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231) (37415538214960769068309624907254377180598666205016667897346753969779931953807900027178607345540476523778878597721574916823619873388340799019109318656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37415538214960769068309624907254377180598666205016667897346753969779931953807900027178607345540476523778878597721574916823619873388340799019109318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * (18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 : Int) = (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 1 * 37415538214960769068309624907254377180598666205016667897346753969779931953807900027178607345540476523778878597721574916823619873388340799019109318656 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2)))) = N3.frac (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231) (18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G027082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G027082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G027082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047359690889 : Int) * 137438953472 - (130919961361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047359690888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (130919961361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1047359690888 : Int) = (1 : Int) * 1099511627776 * (130919961361 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) / q11EdgeS004G027082F03LogDown) = N3.frac (1) (1047359690888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3241870366283295469443967305422044293487945188486651042923244737343973979322937820319910163075762969688183534453656437775885432 : Int) * 18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 - (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515) * (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) = (-49999373545060297357621031751312706887795991644196479099313263325893970805383637085432984615548048312149934994491838087011049645915113988166737272857 : Int) * 66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 * 18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) = N3.frac (-49999373545060297357621031751312706887795991644196479099313263325893970805383637085432984615548048312149934994491838087011049645915113988166737272857) (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-49999373545060297357621031751312706887795991644196479099313263325893970805383637085432984615548048312149934994491838087011049645915113988166737272857 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040) * (19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000 : Int) = (67062204639329333866977346583272819613127036695341187846813879678475057203321570056039751982832980106429287687301453089413585459103478814329815076319658194474316043 : Int) * 1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogK : Rat) * L2.lo)) = N3.frac (67062204639329333866977346583272819613127036695341187846813879678475057203321570056039751982832980106429287687301453089413585459103478814329815076319658194474316043) (19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3241870366283295469443967305422044293487945188486651042923244737343973979322937820319910163075762969688183534453656437775885432 : Int) * 18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 + (38401299504388151491181500087574045922070041197169673355983810687812429468106367360904444276297932674000600199347706591291677231 : Int) * 66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515) * (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) = (-49999373545060297353396888805830010223766026634563334047885558794205306736225417909773617374056347902450446124099065492870983623986866263124652777447 : Int) * 66713814381663145121074564610529263500991283573592836454758495109088651437137051371632050143522222113149905741669987999122915515 * 18707769107480384534154812453627188590299333102508333948673376984889965976903950013589303672770238261889439298860787458411809936694170399509554659328 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) = N3.frac (-49999373545060297353396888805830010223766026634563334047885558794205306736225417909773617374056347902450446124099065492870983623986866263124652777447) (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047359690888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49999373545060297353396888805830010223766026634563334047885558794205306736225417909773617374056347902450446124099065492870983623986866263124652777447 : Int) * 1047359690888 + (1 : Int) * 1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040) * (146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720 : Int) = (-7142767649153985180626988521461339967290822336861999218336479056253134764731772333092273321757748509732009829863020691615386939158477025921760520481 : Int) * 1028927300911421149378514684949495372466463320637958367177035734168948128729717250747411702002363104403919161437343310212649546518179371973025506263040 * 1047359690888 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) / q11EdgeS004G027082F03LogDown)) = N3.frac (-7142767649153985180626988521461339967290822336861999218336479056253134764731772333092273321757748509732009829863020691615386939158477025921760520481) (146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7142767649153985180626988521461339967290822336861999218336479056253134764731772333092273321757748509732009829863020691615386939158477025921760520481 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720) * (2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000 : Int) = (9580314948478295954413710068704698938087375069219354985962801691933073039435393038010539356679769631526736567348624454231180262421844922252417074027549178004455971 : Int) * 146989614415917307054073526421356481780923331519708338168147962024135446961388178678201671714623300629131308776763330030378506645454195996146500894720 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) / q11EdgeS004G027082F03LogDown)) + ((q11EdgeS004G027082F03LogK : Rat) * L2.hi)) = N3.frac (9580314948478295954413710068704698938087375069219354985962801691933073039435393038010539356679769631526736567348624454231180262421844922252417074027549178004455971) (2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3757187597536 : Int) * 19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000 ≤ (67062204639329333866977346583272819613127036695341187846813879678475057203321570056039751982832980106429287687301453089413585459103478814329815076319658194474316043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15432181324584874301853509706256796939536399332511836075220288053316844395230887969615721775986490894786283739997266829910916121373231806584623914392401063201210368 rfl
  have hInt115 : (67062204639329333866977346583272819613127036695341187846813879678475057203321570056039751982832980106429287687301453089413585459103478814329815076319658194474316043 : Int) * 1099511627776 < ((3757187597536 : Int)+1) * 19625230806568549144335073184003741692857042706259887069264139827136004042238564505527719535872709358290084103342882351162901811946475448093900800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4193049481983674842481563477746944753320643373748050994043851773819159647007676535911997759886218463503800363345615521251985690573243641509276885607598936798789631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogK : Rat) * L2.lo))) = N3.frac (3757187597536) 1099511627776 := root129_rdn_cert (3757187597536 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3757187597538 : Int)-1) * 2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000 < (9580314948478295954413710068704698938087375069219354985962801691933073039435393038010539356679769631526736567348624454231180262421844922252417074027549178004455971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2344199257235182296525555304429315169100261574818085799396953237704146932835265943267428826228416006554587358447329956468089524126876738085356175570160055532650495 rfl
  have hInt119 : (9580314948478295954413710068704698938087375069219354985962801691933073039435393038010539356679769631526736567348624454231180262421844922252417074027549178004455971 : Int) * 1099511627776 ≤ (3757187597538 : Int) * 2803604400938364163476439026286248813265291815179983867037734261019429148891223500789674219410387051184297729048983193023271687420925064013414400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 459405143703181866950883721856933644165030240361898067640781023315282216055957557522245393181971044629710370601653236555182163294048325928058224429839944467349504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) / q11EdgeS004G027082F03LogDown)) + ((q11EdgeS004G027082F03LogK : Rat) * L2.hi))) = N3.frac (3757187597538) 1099511627776 := root129_rup_cert (3757187597538 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082F03LogPositive.lo = N3.frac (117412112423) (34359738368) := rfl
  have hBridge122 : q11EdgeS004G027082F03LogPositive.hi = N3.frac (1878593798769) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3757187597536 : Int) * 34359738368 = (117412112423 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogK : Rat) * L2.lo))) = q11EdgeS004G027082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3757187597538 : Int) * 549755813888 = (1878593798769 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082F03LogY * q11EdgeS004G027082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082F03LogY) * q11EdgeS004G027082F03LogP6) / ((1 : Rat) - (q11EdgeS004G027082F03LogY ^ 2))))) + ((q11EdgeS004G027082F03LogUp - q11EdgeS004G027082F03LogDown) / q11EdgeS004G027082F03LogDown)) + ((q11EdgeS004G027082F03LogK : Rat) * L2.hi))) = q11EdgeS004G027082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082F03LogValue : QI := ⟨((117412112423 : Rat) / 34359738368), ((1878593798769 : Rat) / 549755813888)⟩
theorem q11EdgeS004G027082F03LogValue_exact : logI q11EdgeS004G027082F03LogArgument = q11EdgeS004G027082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082F03LogArgument q11EdgeS004G027082F03LogK q11EdgeS004G027082F03LogPositive q11EdgeS004G027082F03LogValue q11EdgeS004G027082F03LogK_exact q11EdgeS004G027082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03LogArgument = N3.frac (1128057891280764327803658141494286956115550201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (1128057891280764327803658141494286956115550201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128057891280764327803658141494286956115550200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F03LogPositive.lo = N3.frac (117412112423) (34359738368) := rfl
  have hBridge10 : q11EdgeS004G027082F03LogPositive.hi = N3.frac (1878593798769) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G027082F03LogValue.lo = N3.frac (117412112423) (34359738368) := rfl
  have hBridge12 : q11EdgeS004G027082F03LogValue.hi = N3.frac (1878593798769) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (117412112423 : Int) * 34359738368 = (117412112423 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS004G027082F03LogPositive.lo = q11EdgeS004G027082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1878593798769 : Int) * 549755813888 = (1878593798769 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G027082F03LogPositive.hi = q11EdgeS004G027082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082F03AtanMagnitude : Rat := ((33161000502228530770101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082F03AtanReduced : Rat := ((5329722035150000000000 : Rat) / 33161000502228530770101)
def q11EdgeS004G027082F03AtanRatio : Rat := ((-11842112361628530770101 : Rat) / 137973724044064123080404)
def q11EdgeS004G027082F03AtanDown : Rat := ((-94369709373 : Rat) / 1099511627776)
def q11EdgeS004G027082F03AtanUp : Rat := ((-23592427343 : Rat) / 274877906944)
def q11EdgeS004G027082F03AtanIndex : Nat := 1
theorem q11EdgeS004G027082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082F03AtanArgument = q11EdgeS004G027082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082F03AtanArgument = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (33161000502228530770101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33161000502228530770101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082F03AtanMagnitude = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33161000502228530770101 : Int) * 5329722035150000000000 = (33161000502228530770101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082F03AtanArgument = q11EdgeS004G027082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082F03AtanMagnitude = q11EdgeS004G027082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G027082F03AtanMagnitude = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (33161000502228530770101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27831278467078530770100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (33161000502228530770101 : Int) = (5329722035150000000000 : Int) * 1 * (33161000502228530770101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082F03AtanMagnitude) = N3.frac (5329722035150000000000) (33161000502228530770101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082F03AtanReduced = N3.frac (5329722035150000000000) (33161000502228530770101) := rfl
  have hInt14 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 33161000502228530770101 = (5329722035150000000000 : Int) * 33161000502228530770101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082F03AtanMagnitude) = q11EdgeS004G027082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082F03AtanIndex_exact : atIdx q11EdgeS004G027082F03AtanReduced = q11EdgeS004G027082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G027082F03AtanReduced = N3.frac (5329722035150000000000) (33161000502228530770101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33161000502228530770101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33161000502228530770100 rfl
  have hInt12 : (1 : Int) * 33161000502228530770101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9476775778971469229899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (33161000502228530770101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33161000502228530770100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5329722035150000000000 : Int) * 8 < (3 : Int) * 33161000502228530770101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56845225225485592310302 rfl
  have hBridge25 : q11EdgeS004G027082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G027082F03AtanIndex]
theorem q11EdgeS004G027082F03AtanRatio_exact : (q11EdgeS004G027082F03AtanReduced - (q11EdgeS004G027082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082F03AtanReduced * ((q11EdgeS004G027082F03AtanIndex : Rat) / 4)) = q11EdgeS004G027082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G027082F03AtanReduced = N3.frac (5329722035150000000000) (33161000502228530770101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G027082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G027082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (132644002008914123080404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (1 : Int) * 33161000502228530770101) * (132644002008914123080404 : Int) = (-11842112361628530770101 : Int) * 33161000502228530770101 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082F03AtanReduced - ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-11842112361628530770101) (132644002008914123080404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (33161000502228530770101 : Int) = (1332430508787500000000 : Int) * 33161000502228530770101 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082F03AtanReduced * ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (33161000502228530770101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33161000502228530770101 + (1332430508787500000000 : Int) * 1) * (33161000502228530770101 : Int) = (34493431011016030770101 : Int) * 1 * 33161000502228530770101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082F03AtanReduced * ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (34493431011016030770101) (33161000502228530770101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (132644002008914123080404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33161000502228530770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (137973724044064123080404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34493431011016030770101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-11842112361628530770101 : Int) * 33161000502228530770101 * (137973724044064123080404 : Int) = (-11842112361628530770101 : Int) * 132644002008914123080404 * (34493431011016030770101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F03AtanReduced - ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F03AtanReduced * ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-11842112361628530770101) (137973724044064123080404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082F03AtanRatio = N3.frac (-11842112361628530770101) (137973724044064123080404) := rfl
  have hInt35 : (137973724044064123080404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (137973724044064123080404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-11842112361628530770101 : Int) * 137973724044064123080404 = (-11842112361628530770101 : Int) * 137973724044064123080404 := rfl
  have hBridge38 : ((q11EdgeS004G027082F03AtanReduced - ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F03AtanReduced * ((q11EdgeS004G027082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082F03AtanDown_exact : rdn q11EdgeS004G027082F03AtanRatio = q11EdgeS004G027082F03AtanDown := by
  have hBridge1 : q11EdgeS004G027082F03AtanRatio = N3.frac (-11842112361628530770101) (137973724044064123080404) := rfl
  have hInt2 : 0 < (137973724044064123080404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-94369709373 : Int) * 137973724044064123080404 ≤ (-11842112361628530770101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108356111596773649501316 rfl
  have hInt4 : (-11842112361628530770101 : Int) * 1099511627776 < ((-94369709373 : Int)+1) * 137973724044064123080404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29617612447290473579087 rfl
  have hBridge5 : (rdn q11EdgeS004G027082F03AtanRatio) = N3.frac (-94369709373) 1099511627776 := root129_rdn_cert (-94369709373 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94369709373 : Int) * 1099511627776 = (-94369709373 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082F03AtanRatio) = q11EdgeS004G027082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082F03AtanUp_exact : rup q11EdgeS004G027082F03AtanRatio = q11EdgeS004G027082F03AtanUp := by
  have hBridge1 : q11EdgeS004G027082F03AtanRatio = N3.frac (-11842112361628530770101) (137973724044064123080404) := rfl
  have hInt2 : 0 < (137973724044064123080404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-94369709372 : Int)-1) * 137973724044064123080404 < (-11842112361628530770101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108356111596773649501315 rfl
  have hInt4 : (-11842112361628530770101 : Int) * 1099511627776 ≤ (-94369709372 : Int) * 137973724044064123080404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29617612447290473579088 rfl
  have hBridge5 : (rup q11EdgeS004G027082F03AtanRatio) = N3.frac (-94369709372) 1099511627776 := root129_rup_cert (-94369709372 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F03AtanUp = N3.frac (-23592427343) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-94369709372 : Int) * 274877906944 = (-23592427343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082F03AtanRatio) = q11EdgeS004G027082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082F03AtanH0 : Rat := ((991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G027082F03AtanH1 : Rat := ((818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G027082F03AtanH2 : Rat := ((135335442246376992789209813939918780104694208947405076103057577092032307157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G027082F03AtanH3 : Rat := ((15984961843078504507583913567888038275320739840311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G027082F03AtanH4 : Rat := ((13218033237336620565289775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F03AtanP1 : Rat := ((8905642047144484053129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082F03AtanP2 : Rat := ((79310460271867796726354084271734583694690641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082F03AtanP3 : Rat := ((706310569775527998507073876426815597961861026010512506689463065689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082F03AtanP4 : Rat := ((6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082F03AtanP5 : Rat := ((56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082F03AtanP6 : Rat := ((498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082F03AtanH6_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 6 0 = q11EdgeS004G027082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082F03AtanH5_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 5 1 = q11EdgeS004G027082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8905642047144484053129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH6)) = q11EdgeS004G027082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 5 0 q11EdgeS004G027082F03AtanH6 q11EdgeS004G027082F03AtanH5 q11EdgeS004G027082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_261a85b8b0cf58e5 : q11EdgeS004G027082F03AtanH4 = N3.frac (13218033237336620565289775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanH4_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 4 2 = q11EdgeS004G027082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH4 = N3.frac (13218033237336620565289775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_261a85b8b0cf58e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8905642047144484053129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8905642047144484053129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH5) = N3.frac (-8905642047144484053129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8905642047144484053129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13218033237336620565289775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH5)) = N3.frac (13218033237336620565289775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13218033237336620565289775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13218033237336620565289775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH5)) = q11EdgeS004G027082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 4 1 q11EdgeS004G027082F03AtanH5 q11EdgeS004G027082F03AtanH4 q11EdgeS004G027082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30a3d27d6711a07d : q11EdgeS004G027082F03AtanH3 = N3.frac (15984961843078504507583913567888038275320739840311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanH3_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 3 3 = q11EdgeS004G027082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH3 = N3.frac (15984961843078504507583913567888038275320739840311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30a3d27d6711a07d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH4 = N3.frac (13218033237336620565289775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_261a85b8b0cf58e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8905642047144484053129 : Int) * (13218033237336620565289775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13079452508775370379517084570153562984931161775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH4) = N3.frac (-13079452508775370379517084570153562984931161775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13079452508775370379517084570153562984931161775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15984961843078504507583913567888038275320739840311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH4)) = N3.frac (15984961843078504507583913567888038275320739840311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15984961843078504507583913567888038275320739840311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15984961843078504507583913567888038275320739840311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH4)) = q11EdgeS004G027082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 3 2 q11EdgeS004G027082F03AtanH4 q11EdgeS004G027082F03AtanH3 q11EdgeS004G027082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ef6b2e9014bba50 : q11EdgeS004G027082F03AtanH2 = N3.frac (135335442246376992789209813939918780104694208947405076103057577092032307157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanH2_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 2 4 = q11EdgeS004G027082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH2 = N3.frac (135335442246376992789209813939918780104694208947405076103057577092032307157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef6b2e9014bba50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH3 = N3.frac (15984961843078504507583913567888038275320739840311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30a3d27d6711a07d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8905642047144484053129 : Int) * (15984961843078504507583913567888038275320739840311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-142356348311720117740818723457189122804410222403516734461220081499883119 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH3) = N3.frac (-142356348311720117740818723457189122804410222403516734461220081499883119) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-142356348311720117740818723457189122804410222403516734461220081499883119 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135335442246376992789209813939918780104694208947405076103057577092032307157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH3)) = N3.frac (135335442246376992789209813939918780104694208947405076103057577092032307157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135335442246376992789209813939918780104694208947405076103057577092032307157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135335442246376992789209813939918780104694208947405076103057577092032307157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH3)) = q11EdgeS004G027082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 2 3 q11EdgeS004G027082F03AtanH3 q11EdgeS004G027082F03AtanH2 q11EdgeS004G027082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ae158ca1ec809572 : q11EdgeS004G027082F03AtanH1 = N3.frac (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanH1_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 1 5 = q11EdgeS004G027082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH1 = N3.frac (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae158ca1ec809572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH2 = N3.frac (135335442246376992789209813939918780104694208947405076103057577092032307157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef6b2e9014bba50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8905642047144484053129 : Int) * (135335442246376992789209813939918780104694208947405076103057577092032307157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1205249004938228893624764971462306860520535239118005763552479965995105362547709439568856434944253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH2) = N3.frac (-1205249004938228893624764971462306860520535239118005763552479965995105362547709439568856434944253) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1205249004938228893624764971462306860520535239118005763552479965995105362547709439568856434944253 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH2)) = N3.frac (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH2)) = q11EdgeS004G027082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 1 4 q11EdgeS004G027082F03AtanH2 q11EdgeS004G027082F03AtanH1 q11EdgeS004G027082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f177f157c01511a : q11EdgeS004G027082F03AtanH0 = N3.frac (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanH0_exact : hsum (-q11EdgeS004G027082F03AtanDown ^ 2) 0 6 = q11EdgeS004G027082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge8 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (-8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F03AtanH0 = N3.frac (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f177f157c01511a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F03AtanH1 = N3.frac (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ae158ca1ec809572
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8905642047144484053129 : Int) * (818739261814735695041209061960890643540479635389957299138953579113569278337903483440133834165749001 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2430466265221782165651199777677920925545245988045831541682749009592259156097196394762806638856552646380106533684187558043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH1) = N3.frac (-2430466265221782165651199777677920925545245988045831541682749009592259156097196394762806638856552646380106533684187558043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2430466265221782165651199777677920925545245988045831541682749009592259156097196394762806638856552646380106533684187558043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH1)) = N3.frac (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F03AtanDown ^ 2)) * q11EdgeS004G027082F03AtanH1)) = q11EdgeS004G027082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F03AtanDown ^ 2) 0 5 q11EdgeS004G027082F03AtanH1 q11EdgeS004G027082F03AtanH0 q11EdgeS004G027082F03AtanH1_exact hBridge33
theorem q11EdgeS004G027082F03AtanP0_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a9ac889fbcdaaaff : q11EdgeS004G027082F03AtanP1 = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP1_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP1 = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9ac889fbcdaaaff
  have hBridge2 : q11EdgeS004G027082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP0 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8905642047144484053129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8905642047144484053129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP0 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 0 q11EdgeS004G027082F03AtanP0 q11EdgeS004G027082F03AtanP1 q11EdgeS004G027082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5854ea5c6e6b4c17 : q11EdgeS004G027082F03AtanP2 = N3.frac (79310460271867796726354084271734583694690641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP2_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP2 = N3.frac (79310460271867796726354084271734583694690641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5854ea5c6e6b4c17
  have hBridge2 : q11EdgeS004G027082F03AtanP1 = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9ac889fbcdaaaff
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8905642047144484053129 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (79310460271867796726354084271734583694690641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP1 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (79310460271867796726354084271734583694690641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79310460271867796726354084271734583694690641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (79310460271867796726354084271734583694690641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP1 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 1 q11EdgeS004G027082F03AtanP1 q11EdgeS004G027082F03AtanP2 q11EdgeS004G027082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d56553ae8e723a7 : q11EdgeS004G027082F03AtanP3 = N3.frac (706310569775527998507073876426815597961861026010512506689463065689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP3_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP3 = N3.frac (706310569775527998507073876426815597961861026010512506689463065689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d56553ae8e723a7
  have hBridge2 : q11EdgeS004G027082F03AtanP2 = N3.frac (79310460271867796726354084271734583694690641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5854ea5c6e6b4c17
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79310460271867796726354084271734583694690641 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (706310569775527998507073876426815597961861026010512506689463065689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP2 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (706310569775527998507073876426815597961861026010512506689463065689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (706310569775527998507073876426815597961861026010512506689463065689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (706310569775527998507073876426815597961861026010512506689463065689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP2 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 2 q11EdgeS004G027082F03AtanP2 q11EdgeS004G027082F03AtanP3 q11EdgeS004G027082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0cc201a7581621bd : q11EdgeS004G027082F03AtanP4 = N3.frac (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP4_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP4 = N3.frac (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cc201a7581621bd
  have hBridge2 : q11EdgeS004G027082F03AtanP3 = N3.frac (706310569775527998507073876426815597961861026010512506689463065689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d56553ae8e723a7
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (706310569775527998507073876426815597961861026010512506689463065689 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP3 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP3 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 3 q11EdgeS004G027082F03AtanP3 q11EdgeS004G027082F03AtanP4 q11EdgeS004G027082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0404b269bc0fa17 : q11EdgeS004G027082F03AtanP5 = N3.frac (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP5_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP5 = N3.frac (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0404b269bc0fa17
  have hBridge2 : q11EdgeS004G027082F03AtanP4 = N3.frac (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0cc201a7581621bd
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6290149108535520109019371989782254202168577061145988276190868389582520774870492692990881 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP4 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP4 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 4 q11EdgeS004G027082F03AtanP4 q11EdgeS004G027082F03AtanP5 q11EdgeS004G027082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_43ff7f8a776d66ef : q11EdgeS004G027082F03AtanP6 = N3.frac (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanP6_exact : (q11EdgeS004G027082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G027082F03AtanP6 = N3.frac (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43ff7f8a776d66ef
  have hBridge2 : q11EdgeS004G027082F03AtanP5 = N3.frac (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0404b269bc0fa17
  have hBridge3 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-94369709373 : Int) * (-94369709373 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8905642047144484053129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F03AtanDown ^ 2) = (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanDown) := pow_two q11EdgeS004G027082F03AtanDown
  have hBridge10 : (q11EdgeS004G027082F03AtanDown ^ 2) = N3.frac (8905642047144484053129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56017816383782320713883921204554100211936832119188911392931394179431646343082768308071986535521907736316516649 : Int) * (8905642047144484053129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F03AtanP5 * (q11EdgeS004G027082F03AtanDown ^ 2)) = N3.frac (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F03AtanP5 * (q11EdgeS004G027082F03AtanDown ^ 2)) = q11EdgeS004G027082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F03AtanDown ^ 2) 5 q11EdgeS004G027082F03AtanP5 q11EdgeS004G027082F03AtanP6 q11EdgeS004G027082F03AtanP5_exact hBridge19
def q11EdgeS004G027082F03AtanSeries : QI := ⟨((-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213 : Rat) / (5005 * 2 ^ 520)), ((-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G027082F03AtanShifted : QI := ⟨((261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211 : Rat) / (477313995361328125 * 2 ^ 520)), ((261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082F03AtanPositive : QI := ⟨((2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082F03AtanValue : QI := ⟨((1551890938585 : Rat) / 1099511627776), ((1551890938587 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_fd6ab27a641f8e75 : q11EdgeS004G027082F03AtanSeries.lo = N3.frac (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6c6ce4426b43890 : q11EdgeS004G027082F03AtanSeries.hi = N3.frac (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanSeries_exact : atser q11EdgeS004G027082F03AtanRatio = q11EdgeS004G027082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082F03AtanRatio q11EdgeS004G027082F03AtanDown q11EdgeS004G027082F03AtanUp q11EdgeS004G027082F03AtanH0 q11EdgeS004G027082F03AtanP6 q11EdgeS004G027082F03AtanSeries
    q11EdgeS004G027082F03AtanDown_exact q11EdgeS004G027082F03AtanUp_exact q11EdgeS004G027082F03AtanH0_exact q11EdgeS004G027082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03AtanDown = N3.frac (-94369709373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082F03AtanUp = N3.frac (-23592427343) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G027082F03AtanH0 = N3.frac (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f177f157c01511a
  have hBridge7 : q11EdgeS004G027082F03AtanP6 = N3.frac (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_43ff7f8a776d66ef
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-94369709373 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94369709372 rfl
  have hBridge11 : q11EdgeS004G027082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-94369709373 : Int) * (991735736798238024851877681443481650691391484251205220898121103258557075320386663537650654373996512456442614675823597391717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-93589813256467743943749248171166438501004918881753343221135954556268154473317760300033228296477322129030063868409697495271694127463441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) = N3.frac (-93589813256467743943749248171166438501004918881753343221135954556268154473317760300033228296477322129030063868409697495271694127463441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082F03AtanDown) = N3.frac (94369709373) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-94369709373) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (94369709373 : Int) * (498874620976631005403368676836507604412933907720405156248948006924761505187064732394782842051429630968349879533027332217274329044721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) = N3.frac (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat)) = N3.frac (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-93589813256467743943749248171166438501004918881753343221135954556268154473317760300033228296477322129030063868409697495271694127463441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) - (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat))) = N3.frac (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-93589813256467743943749248171166438501004918881753343221135954556268154473317760300033228296477322129030063868409697495271694127463441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (47078652995130197404576694668232779664753025153831835537023878250477334721841330795033675105840377393643818692911350296209698122163893489869933 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1470860842082501477719691116553363632403598682103717060392605478338823048711381967424825686258728344856718801005397877275151596804240318183842655180390039926803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) + (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat))) = N3.frac (-1470860842082501477719691116553363632403598682103717060392605478338823048711381967424825686258728344856718801005397877275151596804240318183842655180390039926803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-23592427343 : Int) * 1099511627776 - (-94369709373 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G027082F03AtanUp - q11EdgeS004G027082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1470860842082501477719691116553363632403598682103717060392605478338823048711381967424825686258728344856718801005397877275151596804240318183842655180390039926803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) + (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F03AtanUp - q11EdgeS004G027082F03AtanDown)) = N3.frac (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082F03AtanSeries.lo = N3.frac (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd6ab27a641f8e75
  have hBridge53 : q11EdgeS004G027082F03AtanSeries.hi = N3.frac (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6c6ce4426b43890
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) - (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat))) = q11EdgeS004G027082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082F03AtanDown * q11EdgeS004G027082F03AtanH0) + (((-q11EdgeS004G027082F03AtanDown) * q11EdgeS004G027082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F03AtanUp - q11EdgeS004G027082F03AtanDown)) = q11EdgeS004G027082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_21fc52fe0442b45f : q11EdgeS004G027082F03AtanShifted.lo = N3.frac (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edb5f5eae17fb8c2 : q11EdgeS004G027082F03AtanShifted.hi = N3.frac (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanShifted_exact : atanS q11EdgeS004G027082F03AtanReduced = q11EdgeS004G027082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082F03AtanReduced q11EdgeS004G027082F03AtanRatio q11EdgeS004G027082F03AtanIndex q11EdgeS004G027082F03AtanSeries q11EdgeS004G027082F03AtanShifted
    q11EdgeS004G027082F03AtanIndex_exact q11EdgeS004G027082F03AtanRatio_exact q11EdgeS004G027082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082F03AtanSeries.lo = N3.frac (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fd6ab27a641f8e75
  have hBridge9 : q11EdgeS004G027082F03AtanSeries.hi = N3.frac (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6c6ce4426b43890
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1470860842082537728282497366805365156458493221344058920221973928852186557097634834972561504083440520786550298095990983015545138543968399651396721378377239775213 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G027082F03AtanSeries.lo) = N3.frac (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1470860842066877126225359575435298738268483884743445326688567297728772968128456981872032759330026212810886023689742943484888956656648601065567817312432057595923 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G027082F03AtanSeries.hi) = N3.frac (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082F03AtanShifted.lo = N3.frac (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fc52fe0442b45f
  have hBridge21 : q11EdgeS004G027082F03AtanShifted.hi = N3.frac (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb5f5eae17fb8c2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G027082F03AtanSeries.lo) = q11EdgeS004G027082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G027082F03AtanSeries.hi) = q11EdgeS004G027082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3a59e68616dcbd82 : q11EdgeS004G027082F03AtanPositive.lo = N3.frac (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_949e21457743448e : q11EdgeS004G027082F03AtanPositive.hi = N3.frac (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F03AtanPositive_exact : atanP q11EdgeS004G027082F03AtanMagnitude = q11EdgeS004G027082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082F03AtanMagnitude q11EdgeS004G027082F03AtanReduced q11EdgeS004G027082F03AtanShifted q11EdgeS004G027082F03AtanPositive
    q11EdgeS004G027082F03AtanReduced_exact q11EdgeS004G027082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03AtanMagnitude = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (33161000502228530770101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27831278467078530770100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082F03AtanShifted.lo = N3.frac (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21fc52fe0442b45f
  have hBridge24 : q11EdgeS004G027082F03AtanShifted.hi = N3.frac (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb5f5eae17fb8c2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (261084162126037190797599940751164813334921611267186297016335502160332838976986059381579924032484859882435424113529921065481134333285499127709103660933777547591634737740767837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F03AtanShifted.hi) = N3.frac (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (261084162124543679398188157183829673124436748930072347566239357026300510128796024256443320830969702515059317335598839333845320627284774308496695631770057990633251844026146211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F03AtanShifted.lo) = N3.frac (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082F03AtanPositive.lo = N3.frac (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a59e68616dcbd82
  have hBridge46 : q11EdgeS004G027082F03AtanPositive.hi = N3.frac (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949e21457743448e
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F03AtanShifted.hi) = q11EdgeS004G027082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F03AtanShifted.lo) = q11EdgeS004G027082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082F03AtanValue_exact : atanI q11EdgeS004G027082F03AtanArgument = q11EdgeS004G027082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082F03AtanArgument q11EdgeS004G027082F03AtanMagnitude q11EdgeS004G027082F03AtanPositive q11EdgeS004G027082F03AtanValue
    q11EdgeS004G027082F03AtanMagnitude_exact q11EdgeS004G027082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03AtanArgument = N3.frac (33161000502228530770101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (33161000502228530770101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33161000502228530770101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F03AtanPositive.lo = N3.frac (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a59e68616dcbd82
  have hBridge10 : q11EdgeS004G027082F03AtanPositive.hi = N3.frac (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949e21457743448e
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1551890938585 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 563840385560425875488174467205909965361140750666887551144069098541604805715470152606266114686275392670754656693631483380507341279203653723143628004504145430328577462766665728 rfl
  have hInt13 : (2312401724369573579199396573456101681879459812503027764971195867469957955932425235352709625711947068060528667664009311646766556273351400361969093225578994023906689676942122403 : Int) * 1099511627776 < ((1551890938585 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1074491613691593130453426976056303410323288593377666375992318231190510159385069462112810566522839637983264128712212332159605895622011985500047300053978542569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G027082F03AtanPositive.lo) = N3.frac (1551890938585) 1099511627776 := root129_rdn_cert (1551890938585 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1551890938587 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 567641545184494125258120297685796932551481305950859870870746454758751208805391814848851776396381817009315595597319654031850981422729033585545657997493627779257458715938258943 rfl
  have hInt17 : (2312401724371067090607000017019696917119652682056452781299714159324213054416297207126506803738964923501500157847985968531672463906381344258882067439248791776981027210949157469 : Int) * 1099511627776 ≤ (1551890938587 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1070690454067524880683481145576416443132948038093694056265640874973363756295147799870224904812733213644703189808524161508262255478486605637645270060989060220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G027082F03AtanPositive.hi) = N3.frac (1551890938587) 1099511627776 := root129_rup_cert (1551890938587 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082F03AtanValue.lo = N3.frac (1551890938585) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G027082F03AtanValue.hi = N3.frac (1551890938587) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1551890938585 : Int) * 1099511627776 = (1551890938585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082F03AtanPositive.lo) = q11EdgeS004G027082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1551890938587 : Int) * 1099511627776 = (1551890938587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082F03AtanPositive.hi) = q11EdgeS004G027082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082F03 : EV := ⟨⟨((2803249896197 : Rat) / 549755813888), ((2803249896201 : Rat) / 549755813888)⟩, ⟨((117412112423 : Rat) / 68719476736), ((1878593798769 : Rat) / 1099511627776)⟩, ⟨((1551890938585 : Rat) / 1099511627776), ((1551890938587 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G027082F03AtU_exact : edge q11EdgeS004G027082F03U q11EdgeS004G027082Y = q11EdgeS004G027082F03 := by
  refine q11Edge082_exact q11EdgeS004G027082F03U q11EdgeS004G027082Y q11EdgeS004G027082F03LogArgument q11EdgeS004G027082F03AtanArgument q11EdgeS004G027082F03LogValue q11EdgeS004G027082F03AtanValue q11EdgeS004G027082F03
    q11EdgeS004G027082F03LogArgument_exact q11EdgeS004G027082F03AtanArgument_exact q11EdgeS004G027082F03LogValue_exact q11EdgeS004G027082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F03U = N3.frac (33161000502228530770101) (6083348409525503245000) := rfl
  have hBridge5 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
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
  have hInt17 : 0 < (6083348409525503245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083348409525503244999 rfl
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (33161000502228530770101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33161000502228530770101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082F03LogValue.lo = N3.frac (117412112423) (34359738368) := rfl
  have hBridge25 : q11EdgeS004G027082F03LogValue.hi = N3.frac (1878593798769) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (117412112423 : Int) * (68719476736 : Int) = (117412112423 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) = N3.frac (117412112423) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1878593798769 : Int) * (1099511627776 : Int) = (1878593798769 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) = N3.frac (1878593798769) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082F03AtanValue.lo = N3.frac (1551890938585) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G027082F03AtanValue.hi = N3.frac (1551890938587) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((117412112423 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (48692635687 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) - (1 : Rat)) = N3.frac (48692635687) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (418044519505370421043470008320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33161000502228530770101 : Int) * (48692635687 : Int) * (418044519505370421043470008320000 : Int) = (1614696516471437880405797545194387 : Int) * 6083348409525503245000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) - (1 : Rat))) = N3.frac (1614696516471437880405797545194387) (418044519505370421043470008320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (1551890938585 : Int) * (10451112987634260526086750208 : Int) = (12923667705509515408223046875 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.lo) = N3.frac (12923667705509515408223046875) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (418044519505370421043470008320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (418044519505370421043470008320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1614696516471437880405797545194387 : Int) * 10451112987634260526086750208 + (12923667705509515408223046875 : Int) * 418044519505370421043470008320000) * (418044519505370421043470008320000 : Int) = (2131643224691818496734719420194387 : Int) * 418044519505370421043470008320000 * 10451112987634260526086750208 := rfl
  have hBridge57 : ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.lo)) = N3.frac (2131643224691818496734719420194387) (418044519505370421043470008320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1878593798769 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (779082170993 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) - (1 : Rat)) = N3.frac (779082170993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33161000502228530770101 : Int) * (779082170993 : Int) * (6688712312085926736695520133120000 : Int) = (25835144263576167086994989253880293 : Int) * 6083348409525503245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) - (1 : Rat))) = N3.frac (25835144263576167086994989253880293) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (1551890938587 : Int) * (10451112987634260526086750208 : Int) = (12923667705526170789582890625 : Int) * 1216669681905100649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.hi) = N3.frac (12923667705526170789582890625) (10451112987634260526086750208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10451112987634260526086750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25835144263576167086994989253880293 : Int) * 10451112987634260526086750208 + (12923667705526170789582890625 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (34106291595112916392328039253880293 : Int) * 6688712312085926736695520133120000 * 10451112987634260526086750208 := rfl
  have hBridge77 : ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.hi)) = N3.frac (34106291595112916392328039253880293) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (418044519505370421043470008320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5606499792394 : Int) * 418044519505370421043470008320000 ≤ (2131643224691818496734719420194387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274322146053720057123923990413312 rfl
  have hInt80 : (2131643224691818496734719420194387 : Int) * 1099511627776 < ((5606499792394 : Int)+1) * 418044519505370421043470008320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143722373451650363919546017906687 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.lo))) = N3.frac (5606499792394) 1099511627776 := root129_rdn_cert (5606499792394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5606499792402 : Int)-1) * 6688712312085926736695520133120000 < (34106291595112916392328039253880293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5749256494066863116349596256698367 rfl
  have hInt84 : (34106291595112916392328039253880293 : Int) * 1099511627776 ≤ (5606499792402 : Int) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939455818019063620345923876421632 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.hi))) = N3.frac (5606499792402) 1099511627776 := root129_rup_cert (5606499792402 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082F03.g.lo = N3.frac (2803249896197) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5606499792394 : Int) * 549755813888 = (2803249896197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.lo))) = q11EdgeS004G027082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082F03.g.hi = N3.frac (2803249896201) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5606499792402 : Int) * 549755813888 = (2803249896201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F03AtanValue.hi))) = q11EdgeS004G027082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082F03.l.lo = N3.frac (117412112423) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117412112423 : Int) * 68719476736 = (117412112423 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.lo) = q11EdgeS004G027082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082F03.l.hi = N3.frac (1878593798769) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1878593798769 : Int) * 1099511627776 = (1878593798769 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F03LogValue.hi) = q11EdgeS004G027082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082F03.a.lo = N3.frac (1551890938585) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1551890938585 : Int) * 1099511627776 = (1551890938585 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G027082F03AtanValue.lo = q11EdgeS004G027082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082F03.a.hi = N3.frac (1551890938587) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1551890938587 : Int) * 1099511627776 = (1551890938587 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G027082F03AtanValue.hi = q11EdgeS004G027082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082F03_exact : edge (q11EdgeS004G027082X + frequencyEdge 3) q11EdgeS004G027082Y = q11EdgeS004G027082F03 := by
  rw [q11EdgeS004G027082F03U_exact]
  exact q11EdgeS004G027082F03AtU_exact

end Li2Lean.P0.Q11Data
end
