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
def q11EdgeS004G027082F02U : Rat := ((27077652092703027525101 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082F02LogArgument : Rat := ((761605179825428103771586098023633637185060201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082F02AtanArgument : Rat := ((27077652092703027525101 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082F02U_exact : q11EdgeS004G027082X + frequencyEdge 2 = q11EdgeS004G027082F02U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 2 + (5 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (27077652092703027525101 : Int) * 6083348409525503245000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G027082X + frequencyEdge 2) = N3.frac (27077652092703027525101) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082F02U = N3.frac (27077652092703027525101) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27077652092703027525101 : Int) * 6083348409525503245000 = (27077652092703027525101 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X + frequencyEdge 2) = q11EdgeS004G027082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082F02LogArgument_exact : q11EdgeS004G027082F02U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082F02LogArgument := by
  have hBridge1 : q11EdgeS004G027082F02U = N3.frac (27077652092703027525101) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27077652092703027525101 : Int) * (27077652092703027525101 : Int) * (37007127871676469940066328070505530025000000 : Int) = (733199242853464645936063598023633637185060201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082F02U * q11EdgeS004G027082F02U) = N3.frac (733199242853464645936063598023633637185060201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02U ^ 2) = (q11EdgeS004G027082F02U * q11EdgeS004G027082F02U) := pow_two q11EdgeS004G027082F02U
  have hBridge8 : (q11EdgeS004G027082F02U ^ 2) = N3.frac (733199242853464645936063598023633637185060201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((733199242853464645936063598023633637185060201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082F02U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082F02LogArgument = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 = (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082F02U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082F02AtanArgument_exact : q11EdgeS004G027082F02U / q11EdgeS004G027082Y = q11EdgeS004G027082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G027082F02U = N3.frac (27077652092703027525101) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (27077652092703027525101 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (27077652092703027525101 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082F02U / q11EdgeS004G027082Y) = N3.frac (27077652092703027525101) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082F02AtanArgument = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27077652092703027525101 : Int) * 5329722035150000000000 = (27077652092703027525101 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082F02U / q11EdgeS004G027082Y) = q11EdgeS004G027082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082F02LogK : Int := 4
def q11EdgeS004G027082F02LogDown : Rat := ((1414244023975 : Rat) / 1099511627776)
def q11EdgeS004G027082F02LogUp : Rat := ((176780502997 : Rat) / 137438953472)
def q11EdgeS004G027082F02LogY : Rat := ((314732396199 : Rat) / 2513755651751)
theorem q11EdgeS004G027082F02LogK_exact : logRed q11EdgeS004G027082F02LogArgument = q11EdgeS004G027082F02LogK := by
  have hBridge1 : q11EdgeS004G027082F02LogArgument = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (16029107921676959121122948046915546455979801 : Int) * 761605179825428103771586098023633637185060201 + (-329878386224976269420896410699084691963249865 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082F02LogArgument.num = (761605179825428103771586098023633637185060201 : Int) ∧ q11EdgeS004G027082F02LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (16029107921676959121122948046915546455979801) (-329878386224976269420896410699084691963249865) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 761605179825428103771586098023633637185060201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (761605179825428103771586098023633637185060201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 761605179825428103771586098023633637185060201 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (761605179825428103771586098023633637185060201 : Int) * 1 * (1184228091893647038082122498256176960800000000 : Int) = (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082F02LogArgument / pow2z (5 : Int)) = N3.frac (761605179825428103771586098023633637185060201) (1184228091893647038082122498256176960800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (761605179825428103771586098023633637185060201 : Int) * 3 ≤ (4 : Int) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2452096828098303841013731698953806931644819397 rfl
  have hBridge42 : (q11EdgeS004G027082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1184228091893647038082122498256176960800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1184228091893647038082122498256176960799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (761605179825428103771586098023633637185060201 : Int) * 3 < (2 : Int) * 1184228091893647038082122498256176960800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83640644311009764849486702441453010044819396 rfl
  have hBridge46 : (q11EdgeS004G027082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G027082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 761605179825428103771586098023633637185060201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G027082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G027082F02LogDown_exact : rdn (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK) = q11EdgeS004G027082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogArgument = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (592114045946823519041061249128088480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761605179825428103771586098023633637185060201 : Int) * 1 * (592114045946823519041061249128088480400000000 : Int) = (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK) = N3.frac (761605179825428103771586098023633637185060201) (592114045946823519041061249128088480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (592114045946823519041061249128088480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1414244023975 : Int) * 592114045946823519041061249128088480400000000 ≤ (761605179825428103771586098023633637185060201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535917456153181313949904218874026560063742976 rfl
  have hInt18 : (761605179825428103771586098023633637185060201 : Int) * 1099511627776 < ((1414244023975 : Int)+1) * 592114045946823519041061249128088480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56196589793642205091157030254061920336257023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK)) = N3.frac (1414244023975) 1099511627776 := root129_rdn_cert (1414244023975 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F02LogDown = N3.frac (1414244023975) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414244023975 : Int) * 1099511627776 = (1414244023975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK)) = q11EdgeS004G027082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F02LogUp_exact : rup (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK) = q11EdgeS004G027082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G027082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G027082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogArgument = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (592114045946823519041061249128088480400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (761605179825428103771586098023633637185060201 : Int) * 1 * (592114045946823519041061249128088480400000000 : Int) = (761605179825428103771586098023633637185060201 : Int) * 37007127871676469940066328070505530025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK) = N3.frac (761605179825428103771586098023633637185060201) (592114045946823519041061249128088480400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (592114045946823519041061249128088480400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1414244023976 : Int)-1) * 592114045946823519041061249128088480400000000 < (761605179825428103771586098023633637185060201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535917456153181313949904218874026560063742975 rfl
  have hInt18 : (761605179825428103771586098023633637185060201 : Int) * 1099511627776 ≤ (1414244023976 : Int) * 592114045946823519041061249128088480400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56196589793642205091157030254061920336257024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK)) = N3.frac (1414244023976) 1099511627776 := root129_rup_cert (1414244023976 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082F02LogUp = N3.frac (176780502997) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1414244023976 : Int) * 137438953472 = (176780502997 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082F02LogArgument / pow2z q11EdgeS004G027082F02LogK)) = q11EdgeS004G027082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082F02LogY_exact : logCoordinate q11EdgeS004G027082F02LogDown = q11EdgeS004G027082F02LogY := by
  have hBridge1 : q11EdgeS004G027082F02LogDown = N3.frac (1414244023975) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1414244023975 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (314732396199 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082F02LogDown - (1 : Rat)) = N3.frac (314732396199) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1414244023975 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2513755651751 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082F02LogDown + (1 : Rat)) = N3.frac (2513755651751) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314732396199 : Int) * 1099511627776 * (2513755651751 : Int) = (314732396199 : Int) * 1099511627776 * (2513755651751 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082F02LogDown - (1 : Rat)) / (q11EdgeS004G027082F02LogDown + (1 : Rat))) = N3.frac (314732396199) (2513755651751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082F02LogDown = ((q11EdgeS004G027082F02LogDown - (1 : Rat)) / (q11EdgeS004G027082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082F02LogDown = N3.frac (314732396199) (2513755651751) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt23 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314732396199 : Int) * 2513755651751 = (314732396199 : Int) * 2513755651751 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082F02LogDown = q11EdgeS004G027082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082F02LogH0 : Rat := ((3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012 : Rat) / 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385)
def q11EdgeS004G027082F02LogH1 : Rat := ((619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281 : Rat) / 1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155)
def q11EdgeS004G027082F02LogH2 : Rat := ((19648270029640169245017898731981738748136717265052575856335565018493072462432 : Rat) / 97140221577427281618176939507651297756772170714667655172997371137100897730385)
def q11EdgeS004G027082F02LogH3 : Rat := ((444646753950215321275716961309461161866149638243671 : Rat) / 3074559947822435559738474035755380694169108174364077)
def q11EdgeS004G027082F02LogH4 : Rat := ((70400150574765521469854420 : Rat) / 625577780194299384147234099)
def q11EdgeS004G027082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F02LogP1 : Rat := ((99056481217164309647601 : Rat) / 6318967476710094789366001)
def q11EdgeS004G027082F02LogP2 : Rat := ((9812186471126425672131747688881128764805055201 : Rat) / 39929349971719942334265896568251697326871534732001)
def q11EdgeS004G027082F02LogP3 : Rat := ((971960664876448534325131148056743378265874665637828882648539662222801 : Rat) / 252312263837473458748511531188704669498109534323812091358434730226236098001)
def q11EdgeS004G027082F02LogP4 : Rat := ((96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401 : Rat) / 1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001)
def q11EdgeS004G027082F02LogP5 : Rat := ((9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001 : Rat) / 10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001)
def q11EdgeS004G027082F02LogP6 : Rat := ((944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601 : Rat) / 63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001)
theorem q11EdgeS004G027082F02LogH6_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 6 0 = q11EdgeS004G027082F02LogH6 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082F02LogH5_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 5 1 = q11EdgeS004G027082F02LogH5 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6318967476710094789366001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH6)) = q11EdgeS004G027082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 5 0 q11EdgeS004G027082F02LogH6 q11EdgeS004G027082F02LogH5 q11EdgeS004G027082F02LogH6_exact hBridge32
theorem q11EdgeS004G027082F02LogH4_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 4 2 = q11EdgeS004G027082F02LogH4 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH4 = N3.frac (70400150574765521469854420) (625577780194299384147234099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69508642243811042683026011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (1 : Int) * (69508642243811042683026011 : Int) = (99056481217164309647601 : Int) * 6318967476710094789366001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH5) = N3.frac (99056481217164309647601) (69508642243811042683026011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69508642243811042683026011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625577780194299384147234099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69508642243811042683026011 + (99056481217164309647601 : Int) * 9) * (625577780194299384147234099 : Int) = (70400150574765521469854420 : Int) * 9 * 69508642243811042683026011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH5)) = N3.frac (70400150574765521469854420) (625577780194299384147234099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625577780194299384147234099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625577780194299384147234099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70400150574765521469854420 : Int) * 625577780194299384147234099 = (70400150574765521469854420 : Int) * 625577780194299384147234099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH5)) = q11EdgeS004G027082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 4 1 q11EdgeS004G027082F02LogH5 q11EdgeS004G027082F02LogH4 q11EdgeS004G027082F02LogH5_exact hBridge32
theorem q11EdgeS004G027082F02LogH3_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 3 3 = q11EdgeS004G027082F02LogH3 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH3 = N3.frac (444646753950215321275716961309461161866149638243671) (3074559947822435559738474035755380694169108174364077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH4 = N3.frac (70400150574765521469854420) (625577780194299384147234099) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625577780194299384147234099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (439222849688919365676924862250768670595586882052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (70400150574765521469854420 : Int) * (439222849688919365676924862250768670595586882052011 : Int) = (774843465899422228398871294098927324366108027380 : Int) * 6318967476710094789366001 * 625577780194299384147234099 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH4) = N3.frac (774843465899422228398871294098927324366108027380) (439222849688919365676924862250768670595586882052011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (439222849688919365676924862250768670595586882052011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3074559947822435559738474035755380694169108174364077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 439222849688919365676924862250768670595586882052011 + (774843465899422228398871294098927324366108027380 : Int) * 7) * (3074559947822435559738474035755380694169108174364077 : Int) = (444646753950215321275716961309461161866149638243671 : Int) * 7 * 439222849688919365676924862250768670595586882052011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH4)) = N3.frac (444646753950215321275716961309461161866149638243671) (3074559947822435559738474035755380694169108174364077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3074559947822435559738474035755380694169108174364077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3074559947822435559738474035755380694169108174364077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (444646753950215321275716961309461161866149638243671 : Int) * 3074559947822435559738474035755380694169108174364077 = (444646753950215321275716961309461161866149638243671 : Int) * 3074559947822435559738474035755380694169108174364077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH4)) = q11EdgeS004G027082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 3 2 q11EdgeS004G027082F02LogH4 q11EdgeS004G027082F02LogH3 q11EdgeS004G027082F02LogH4_exact hBridge32
theorem q11EdgeS004G027082F02LogH2_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 2 4 = q11EdgeS004G027082F02LogH2 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH2 = N3.frac (19648270029640169245017898731981738748136717265052575856335565018493072462432) (97140221577427281618176939507651297756772170714667655172997371137100897730385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH3 = N3.frac (444646753950215321275716961309461161866149638243671) (3074559947822435559738474035755380694169108174364077) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3074559947822435559738474035755380694169108174364077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19428044315485456323635387901530259551354434142933531034599474227420179546077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (444646753950215321275716961309461161866149638243671 : Int) * (19428044315485456323635387901530259551354434142933531034599474227420179546077 : Int) = (44045142830942584276502166090295839356456624423808964347218158214578583271 : Int) * 6318967476710094789366001 * 3074559947822435559738474035755380694169108174364077 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH3) = N3.frac (44045142830942584276502166090295839356456624423808964347218158214578583271) (19428044315485456323635387901530259551354434142933531034599474227420179546077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19428044315485456323635387901530259551354434142933531034599474227420179546077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97140221577427281618176939507651297756772170714667655172997371137100897730385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19428044315485456323635387901530259551354434142933531034599474227420179546077 + (44045142830942584276502166090295839356456624423808964347218158214578583271 : Int) * 5) * (97140221577427281618176939507651297756772170714667655172997371137100897730385 : Int) = (19648270029640169245017898731981738748136717265052575856335565018493072462432 : Int) * 5 * 19428044315485456323635387901530259551354434142933531034599474227420179546077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH3)) = N3.frac (19648270029640169245017898731981738748136717265052575856335565018493072462432) (97140221577427281618176939507651297756772170714667655172997371137100897730385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97140221577427281618176939507651297756772170714667655172997371137100897730385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97140221577427281618176939507651297756772170714667655172997371137100897730385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19648270029640169245017898731981738748136717265052575856335565018493072462432 : Int) * 97140221577427281618176939507651297756772170714667655172997371137100897730385 = (19648270029640169245017898731981738748136717265052575856335565018493072462432 : Int) * 97140221577427281618176939507651297756772170714667655172997371137100897730385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH3)) = q11EdgeS004G027082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 2 3 q11EdgeS004G027082F02LogH3 q11EdgeS004G027082F02LogH2 q11EdgeS004G027082F02LogH3_exact hBridge32
theorem q11EdgeS004G027082F02LogH1_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 1 5 = q11EdgeS004G027082F02LogH1 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH1 = N3.frac (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281) (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH2 = N3.frac (19648270029640169245017898731981738748136717265052575856335565018493072462432) (97140221577427281618176939507651297756772170714667655172997371137100897730385) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97140221577427281618176939507651297756772170714667655172997371137100897730385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (19648270029640169245017898731981738748136717265052575856335565018493072462432 : Int) * (613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385 : Int) = (1946288491140823858412356022606840110657395251755793681739761347955133107510907165924105959231425632 : Int) * 6318967476710094789366001 * 97140221577427281618176939507651297756772170714667655172997371137100897730385 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH2) = N3.frac (1946288491140823858412356022606840110657395251755793681739761347955133107510907165924105959231425632) (613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385 + (1946288491140823858412356022606840110657395251755793681739761347955133107510907165924105959231425632 : Int) * 3) * (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 : Int) = (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281 : Int) * 3 * 613825900828175173480342622103130898598120895690815779702333820707775112904831594837378381133983640385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH2)) = N3.frac (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281) (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281 : Int) * 1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 = (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281 : Int) * 1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH2)) = q11EdgeS004G027082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 1 4 q11EdgeS004G027082F02LogH2 q11EdgeS004G027082F02LogH1 q11EdgeS004G027082F02LogH2_exact hBridge32
theorem q11EdgeS004G027082F02LogH0_exact : hsum (q11EdgeS004G027082F02LogY ^ 2) 0 6 = q11EdgeS004G027082F02LogH0 := by
  have hBridge1 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt2 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge6 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge8 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082F02LogH0 = N3.frac (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012) (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082F02LogH1 = N3.frac (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281) (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155) := rfl
  have hInt19 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99056481217164309647601 : Int) * (619664766301597645055579690170951418930093081446083160747553104751640512227364316335150699011677917281 : Int) * (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) = (20460603761364239527973744676535967509073008449805627441825506638388360845250315908553204951973588325320964609516384912697627 : Int) * 6318967476710094789366001 * 1841477702484525520441027866309392695794362687072447339107001462123325338714494784512135143401950921155 := rfl
  have hBridge23 : ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH1) = N3.frac (20460603761364239527973744676535967509073008449805627441825506638388360845250315908553204951973588325320964609516384912697627) (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 + (20460603761364239527973744676535967509073008449805627441825506638388360845250315908553204951973588325320964609516384912697627 : Int) * 1) * (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) = (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012 : Int) * 1 * 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH1)) = N3.frac (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012) (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012 : Int) * 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 = (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012 : Int) * 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082F02LogY ^ 2) * q11EdgeS004G027082F02LogH1)) = q11EdgeS004G027082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 0 5 q11EdgeS004G027082F02LogH1 q11EdgeS004G027082F02LogH0 q11EdgeS004G027082F02LogH1_exact hBridge32
theorem q11EdgeS004G027082F02LogP0_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F02LogP0 := by
  have hBridge1 : q11EdgeS004G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082F02LogP1_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F02LogP1 := by
  have hBridge1 : q11EdgeS004G027082F02LogP1 = N3.frac (99056481217164309647601) (6318967476710094789366001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99056481217164309647601 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 1 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP0 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99056481217164309647601 : Int) * 6318967476710094789366001 = (99056481217164309647601 : Int) * 6318967476710094789366001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP0 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 0 q11EdgeS004G027082F02LogP0 q11EdgeS004G027082F02LogP1 q11EdgeS004G027082F02LogP0_exact hBridge19
theorem q11EdgeS004G027082F02LogP2_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F02LogP2 := by
  have hBridge1 : q11EdgeS004G027082F02LogP2 = N3.frac (9812186471126425672131747688881128764805055201) (39929349971719942334265896568251697326871534732001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP1 = N3.frac (99056481217164309647601) (6318967476710094789366001) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39929349971719942334265896568251697326871534732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99056481217164309647601 : Int) * (99056481217164309647601 : Int) * (39929349971719942334265896568251697326871534732001 : Int) = (9812186471126425672131747688881128764805055201 : Int) * 6318967476710094789366001 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP1 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (9812186471126425672131747688881128764805055201) (39929349971719942334265896568251697326871534732001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39929349971719942334265896568251697326871534732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39929349971719942334265896568251697326871534732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9812186471126425672131747688881128764805055201 : Int) * 39929349971719942334265896568251697326871534732001 = (9812186471126425672131747688881128764805055201 : Int) * 39929349971719942334265896568251697326871534732001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP1 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 1 q11EdgeS004G027082F02LogP1 q11EdgeS004G027082F02LogP2 q11EdgeS004G027082F02LogP1_exact hBridge19
theorem q11EdgeS004G027082F02LogP3_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F02LogP3 := by
  have hBridge1 : q11EdgeS004G027082F02LogP3 = N3.frac (971960664876448534325131148056743378265874665637828882648539662222801) (252312263837473458748511531188704669498109534323812091358434730226236098001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP2 = N3.frac (9812186471126425672131747688881128764805055201) (39929349971719942334265896568251697326871534732001) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (39929349971719942334265896568251697326871534732001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (252312263837473458748511531188704669498109534323812091358434730226236098001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9812186471126425672131747688881128764805055201 : Int) * (99056481217164309647601 : Int) * (252312263837473458748511531188704669498109534323812091358434730226236098001 : Int) = (971960664876448534325131148056743378265874665637828882648539662222801 : Int) * 39929349971719942334265896568251697326871534732001 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP2 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (971960664876448534325131148056743378265874665637828882648539662222801) (252312263837473458748511531188704669498109534323812091358434730226236098001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (252312263837473458748511531188704669498109534323812091358434730226236098001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (252312263837473458748511531188704669498109534323812091358434730226236098001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (971960664876448534325131148056743378265874665637828882648539662222801 : Int) * 252312263837473458748511531188704669498109534323812091358434730226236098001 = (971960664876448534325131148056743378265874665637828882648539662222801 : Int) * 252312263837473458748511531188704669498109534323812091358434730226236098001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP2 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 2 q11EdgeS004G027082F02LogP2 q11EdgeS004G027082F02LogP3 q11EdgeS004G027082F02LogP2_exact hBridge19
theorem q11EdgeS004G027082F02LogP4_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F02LogP4 := by
  have hBridge1 : q11EdgeS004G027082F02LogP4 = N3.frac (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401) (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP3 = N3.frac (971960664876448534325131148056743378265874665637828882648539662222801) (252312263837473458748511531188704669498109534323812091358434730226236098001) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (252312263837473458748511531188704669498109534323812091358434730226236098001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (971960664876448534325131148056743378265874665637828882648539662222801 : Int) * (99056481217164309647601 : Int) * (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 : Int) = (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401 : Int) * 252312263837473458748511531188704669498109534323812091358434730226236098001 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP3 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401) (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401 : Int) * 1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 = (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401 : Int) * 1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP3 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 3 q11EdgeS004G027082F02LogP3 q11EdgeS004G027082F02LogP4 q11EdgeS004G027082F02LogP3_exact hBridge19
theorem q11EdgeS004G027082F02LogP5_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F02LogP5 := by
  have hBridge1 : q11EdgeS004G027082F02LogP5 = N3.frac (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001) (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP4 = N3.frac (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401) (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96279003344156458380372416255423821750678051909264308147530151631055132861065917004657150401 : Int) * (99056481217164309647601 : Int) * (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 : Int) = (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001 : Int) * 1594352989164091359689201615852288048306807521274846181045022910929286007545017129447736054893464001 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP4 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001) (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001 : Int) * 10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 = (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001 : Int) * 10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP4 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 4 q11EdgeS004G027082F02LogP4 q11EdgeS004G027082F02LogP5 q11EdgeS004G027082F02LogP4_exact hBridge19
theorem q11EdgeS004G027082F02LogP6_exact : (q11EdgeS004G027082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F02LogP6 := by
  have hBridge1 : q11EdgeS004G027082F02LogP6 = N3.frac (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601) (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001) := rfl
  have hBridge2 : q11EdgeS004G027082F02LogP5 = N3.frac (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001) (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001) := rfl
  have hBridge3 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hInt4 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge8 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge10 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge9.trans hBridge8
  have hInt11 : (10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9537059286367733975375456340469382488550466078120945477896336933681662434476636242618905895937667647875213165838001 : Int) * (99056481217164309647601 : Int) * (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 : Int) = (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601 : Int) * 10074664684923415478984212007799527526158930613761128646977922235367739538124010418714486927288409302118099057096253506830001 * 6318967476710094789366001 := rfl
  have hBridge15 : (q11EdgeS004G027082F02LogP5 * (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601) (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601 : Int) * 63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 = (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601 : Int) * 63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 := rfl
  have hBridge19 : (q11EdgeS004G027082F02LogP5 * (q11EdgeS004G027082F02LogY ^ 2)) = q11EdgeS004G027082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02LogY ^ 2) 5 q11EdgeS004G027082F02LogP5 q11EdgeS004G027082F02LogP6 q11EdgeS004G027082F02LogP5_exact hBridge19
def q11EdgeS004G027082F02LogPositive : QI := ⟨((1662636263589 : Rat) / 549755813888), ((831318131797 : Rat) / 274877906944)⟩
theorem q11EdgeS004G027082F02LogPositive_exact : logPos q11EdgeS004G027082F02LogArgument q11EdgeS004G027082F02LogK = q11EdgeS004G027082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082F02LogArgument q11EdgeS004G027082F02LogK q11EdgeS004G027082F02LogDown q11EdgeS004G027082F02LogUp q11EdgeS004G027082F02LogY q11EdgeS004G027082F02LogH0 q11EdgeS004G027082F02LogP6 q11EdgeS004G027082F02LogPositive
    q11EdgeS004G027082F02LogDown_exact q11EdgeS004G027082F02LogUp_exact q11EdgeS004G027082F02LogY_exact q11EdgeS004G027082F02LogH0_exact q11EdgeS004G027082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02LogDown = N3.frac (1414244023975) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082F02LogUp = N3.frac (176780502997) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G027082F02LogY = N3.frac (314732396199) (2513755651751) := rfl
  have hBridge7 : q11EdgeS004G027082F02LogH0 = N3.frac (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012) (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385) := rfl
  have hBridge8 : q11EdgeS004G027082F02LogP6 = N3.frac (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601) (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1414244023975 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414244023974 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2513755651751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513755651750 rfl
  have hInt15 : (0 : Int) * 2513755651751 ≤ (314732396199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314732396199 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G027082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314732396199 : Int) * (3899206507456879198936895367679354065080261294747840156528325567254968083022994327113630671958011169640789101591573985042248012 : Int) * (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) = (1227206607366637551947888692459466242803242028553021945943995138799352035557092576188456616740047370535452236033120524940338101066404106388 : Int) * 2513755651751 * 3878745903695514959408921623002818097571188286298034529086500060616579722177744011205077467006037581315468136982057600129550385 := rfl
  have hBridge21 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0) = N3.frac (1227206607366637551947888692459466242803242028553021945943995138799352035557092576188456616740047370535452236033120524940338101066404106388) (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1227206607366637551947888692459466242803242028553021945943995138799352035557092576188456616740047370535452236033120524940338101066404106388 : Int) * (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) = (2454413214733275103895777384918932485606484057106043891887990277598704071114185152376913233480094741070904472066241049880676202132808212776 : Int) * 1 * 9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) = N3.frac (2454413214733275103895777384918932485606484057106043891887990277598704071114185152376913233480094741070904472066241049880676202132808212776) (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (160029401334940092473080687870327792985993728090818735699160061189259158521999679671729115855494362629218588048153127473982877937206001263435461139083372574847751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314732396199 : Int) * (944707534067067895537124558425299799483655045935606897884119945232071051254451406054445802623932709129641322270387286953028814516164285601 : Int) * (160029401334940092473080687870327792985993728090818735699160061189259158521999679671729115855494362629218588048153127473982877937206001263435461139083372574847751 : Int) = (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 2513755651751 * 63661478482790816859909978739829155714698394187351442642051420201890793064349313751339939296366426434996168128145166807124109639666721498718076196001 := rfl
  have hBridge31 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) = N3.frac (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599) (160029401334940092473080687870327792985993728090818735699160061189259158521999679671729115855494362629218588048153127473982877937206001263435461139083372574847751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2513755651751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (314732396199 : Int) * (314732396199 : Int) * (6318967476710094789366001 : Int) = (99056481217164309647601 : Int) * 2513755651751 * 2513755651751 := rfl
  have hBridge36 : (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) = N3.frac (99056481217164309647601) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G027082F02LogY ^ 2) = (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogY) := pow_two q11EdgeS004G027082F02LogY
  have hBridge38 : (q11EdgeS004G027082F02LogY ^ 2) = N3.frac (99056481217164309647601) (6318967476710094789366001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6318967476710094789366001 - (99056481217164309647601 : Int) * 1) * (6318967476710094789366001 : Int) = (6219910995492930479718400 : Int) * 1 * 6318967476710094789366001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2)) = N3.frac (6219910995492930479718400) (6318967476710094789366001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (160029401334940092473080687870327792985993728090818735699160061189259158521999679671729115855494362629218588048153127473982877937206001263435461139083372574847751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6318967476710094789366001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (157520771650430037637185273884898804714063973915575462533510817457539650164033309000968169336428807227924446594343229129099193595577166384883597174881531618918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6219910995492930479718400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 6318967476710094789366001 * (157520771650430037637185273884898804714063973915575462533510817457539650164033309000968169336428807227924446594343229129099193595577166384883597174881531618918400 : Int) = (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 160029401334940092473080687870327792985993728090818735699160061189259158521999679671729115855494362629218588048153127473982877937206001263435461139083372574847751 * (6219910995492930479718400 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))) = N3.frac (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599) (157520771650430037637185273884898804714063973915575462533510817457539650164033309000968169336428807227924446594343229129099193595577166384883597174881531618918400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (157520771650430037637185273884898804714063973915575462533510817457539650164033309000968169336428807227924446594343229129099193595577166384883597174881531618918400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * (78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 : Int) = (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 1 * 157520771650430037637185273884898804714063973915575462533510817457539650164033309000968169336428807227924446594343229129099193595577166384883597174881531618918400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2)))) = N3.frac (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599) (78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G027082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G027082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G027082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G027082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((176780502997 : Int) * 1099511627776 - (1414244023975 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1414244023975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1414244023975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1414244023975 : Int) = (1 : Int) * 1099511627776 * (1414244023975 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) / q11EdgeS004G027082F02LogDown) = N3.frac (1) (1414244023975) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2454413214733275103895777384918932485606484057106043891887990277598704071114185152376913233480094741070904472066241049880676202132808212776 : Int) * 78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 - (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135) * (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) = (1526623174157370474370055063708907445651527889708245354237416650152132056997800837004474184499071907875501093474187966407376779503232394263515481034334527318271717 : Int) * 9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 * 78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) = N3.frac (1526623174157370474370055063708907445651527889708245354237416650152132056997800837004474184499071907875501093474187966407376779503232394263515481034334527318271717) (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G027082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1526623174157370474370055063708907445651527889708245354237416650152132056997800837004474184499071907875501093474187966407376779503232394263515481034334527318271717 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) * (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Int) = (349829202681012004629034647767681776648119388557835562839652998845440703219230477381471743444742375081509336847121010733556950899885324507184499101011190773970581064015663004049 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogK : Rat) * L2.lo)) = N3.frac (349829202681012004629034647767681776648119388557835562839652998845440703219230477381471743444742375081509336847121010733556950899885324507184499101011190773970581064015663004049) (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2454413214733275103895777384918932485606484057106043891887990277598704071114185152376913233480094741070904472066241049880676202132808212776 : Int) * 78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 + (297330065904176702736423430435524380036444975542050974826382173393218367104734435892720463716808143209305697095565773802473368353364700425547722830599 : Int) * 9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135) * (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) = (1526623174203159304519298275930316653938598644233857880470892500275394911700356465538603287626550859287889547528421043760093908668813292989933644899868876634183963 : Int) * 9750219437120640686244544084155525720569760320742652570694137326530731366439365405953656554994206198871664266617005948806680870080267974135 * 78760385825215018818592636942449402357031986957787731266755408728769825082016654500484084668214403613962223297171614564549596797788583192441798587440765809459200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) = N3.frac (1526623174203159304519298275930316653938598644233857880470892500275394911700356465538603287626550859287889547528421043760093908668813292989933644899868876634183963) (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1414244023975 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1526623174203159304519298275930316653938598644233857880470892500275394911700356465538603287626550859287889547528421043760093908668813292989933644899868876634183963 : Int) * 1414244023975 + (1 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) * (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) = (1526623174207447496377090959978084954881946177520005357469461272189473288438802019648843898584432686472049920376409193021018003655827656593215931066276658920413467 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 * 1414244023975 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) / q11EdgeS004G027082F02LogDown)) = N3.frac (1526623174207447496377090959978084954881946177520005357469461272189473288438802019648843898584432686472049920376409193021018003655827656593215931066276658920413467) (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G027082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1526623174207447496377090959978084954881946177520005357469461272189473288438802019648843898584432686472049920376409193021018003655827656593215931066276658920413467 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400) * (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Int) = (349829202681967148024101750106536446887120563865873023532211487195743205902319959660921794184233301980135624783904443940625233769760738775975349279646998101725819100456164329071 : Int) * 6064549708541556449031633044568603981491462995749655307540166472115276531315282396537274519452509078275091193882214321470318953429720905818018491232938967328358400 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) / q11EdgeS004G027082F02LogDown)) + ((q11EdgeS004G027082F02LogK : Rat) * L2.hi)) = N3.frac (349829202681967148024101750106536446887120563865873023532211487195743205902319959660921794184233301980135624783904443940625233769760738775975349279646998101725819100456164329071) (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3325272527178 : Int) * 115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 ≤ (349829202681012004629034647767681776648119388557835562839652998845440703219230477381471743444742375081509336847121010733556950899885324507184499101011190773970581064015663004049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32702888799259664262841183655665442180915436306910907769536175230376072562295227311361538905718248095120004585974265187565415986124037531167604633682061328423688741778068865024 rfl
  have hInt114 : (349829202681012004629034647767681776648119388557835562839652998845440703219230477381471743444742375081509336847121010733556950899885324507184499101011190773970581064015663004049 : Int) * 1099511627776 < ((3325272527178 : Int)+1) * 115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82969217152842166201171592615555794648679423688924497724012532199801168406700484902865651483009113169587392758275733314599786220100802743986861828127840239576311258221931134975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogK : Rat) * L2.lo))) = N3.frac (3325272527178) 1099511627776 := root129_rdn_cert (3325272527178 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3325272527188 : Int)-1) * 115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 < (349829202681967148024101750106536446887120563865873023532211487195743205902319959660921794184233301980135624783904443940625233769760738775975349279646998101725819100456164329071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41845204300067931428401403198559534031968318404992074454635435449105033584566020046778385298785184389978659581144045706012133130664950261574300497463464773469305590202127876095 rfl
  have hInt118 : (349829202681967148024101750106536446887120563865873023532211487195743205902319959660921794184233301980135624783904443940625233769760738775975349279646998101725819100456164329071 : Int) * 1099511627776 ≤ (3325272527188 : Int) * 115672105952101830464012776271221236829594859995835405493548707430177240968995712214227190388727361264707397344249998502165202206224840275154466461809901568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73826901652033899035611373072661702797626541590843331038913271981072207384429692167448805089942176874728737763105952796153069075559890013580165964346436794530694409797872123904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) / q11EdgeS004G027082F02LogDown)) + ((q11EdgeS004G027082F02LogK : Rat) * L2.hi))) = N3.frac (3325272527188) 1099511627776 := root129_rup_cert (3325272527188 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G027082F02LogPositive.lo = N3.frac (1662636263589) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G027082F02LogPositive.hi = N3.frac (831318131797) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3325272527178 : Int) * 549755813888 = (1662636263589 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogK : Rat) * L2.lo))) = q11EdgeS004G027082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3325272527188 : Int) * 274877906944 = (831318131797 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G027082F02LogY * q11EdgeS004G027082F02LogP6) / ((1 : Rat) - (q11EdgeS004G027082F02LogY ^ 2))))) + ((q11EdgeS004G027082F02LogUp - q11EdgeS004G027082F02LogDown) / q11EdgeS004G027082F02LogDown)) + ((q11EdgeS004G027082F02LogK : Rat) * L2.hi))) = q11EdgeS004G027082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G027082F02LogValue : QI := ⟨((1662636263589 : Rat) / 549755813888), ((831318131797 : Rat) / 274877906944)⟩
theorem q11EdgeS004G027082F02LogValue_exact : logI q11EdgeS004G027082F02LogArgument = q11EdgeS004G027082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082F02LogArgument q11EdgeS004G027082F02LogK q11EdgeS004G027082F02LogPositive q11EdgeS004G027082F02LogValue q11EdgeS004G027082F02LogK_exact q11EdgeS004G027082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02LogArgument = N3.frac (761605179825428103771586098023633637185060201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (761605179825428103771586098023633637185060201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 761605179825428103771586098023633637185060200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F02LogPositive.lo = N3.frac (1662636263589) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G027082F02LogPositive.hi = N3.frac (831318131797) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G027082F02LogValue.lo = N3.frac (1662636263589) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G027082F02LogValue.hi = N3.frac (831318131797) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1662636263589 : Int) * 549755813888 = (1662636263589 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G027082F02LogPositive.lo = q11EdgeS004G027082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (831318131797 : Int) * 274877906944 = (831318131797 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G027082F02LogPositive.hi = q11EdgeS004G027082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082F02AtanMagnitude : Rat := ((27077652092703027525101 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082F02AtanReduced : Rat := ((5329722035150000000000 : Rat) / 27077652092703027525101)
def q11EdgeS004G027082F02AtanRatio : Rat := ((-5758763952103027525101 : Rat) / 113640330405962110100404)
def q11EdgeS004G027082F02AtanDown : Rat := ((-55718140773 : Rat) / 1099511627776)
def q11EdgeS004G027082F02AtanUp : Rat := ((-13929535193 : Rat) / 274877906944)
def q11EdgeS004G027082F02AtanIndex : Nat := 1
theorem q11EdgeS004G027082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082F02AtanArgument = q11EdgeS004G027082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082F02AtanArgument = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (0 : Int) * 5329722035150000000000 ≤ (27077652092703027525101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27077652092703027525101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G027082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082F02AtanMagnitude = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27077652092703027525101 : Int) * 5329722035150000000000 = (27077652092703027525101 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082F02AtanArgument = q11EdgeS004G027082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082F02AtanMagnitude = q11EdgeS004G027082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G027082F02AtanMagnitude = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt5 : (1 : Int) * 5329722035150000000000 < (27077652092703027525101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21747930057553027525100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5329722035150000000000 * (27077652092703027525101 : Int) = (5329722035150000000000 : Int) * 1 * (27077652092703027525101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G027082F02AtanMagnitude) = N3.frac (5329722035150000000000) (27077652092703027525101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G027082F02AtanReduced = N3.frac (5329722035150000000000) (27077652092703027525101) := rfl
  have hInt14 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5329722035150000000000 : Int) * 27077652092703027525101 = (5329722035150000000000 : Int) * 27077652092703027525101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G027082F02AtanMagnitude) = q11EdgeS004G027082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G027082F02AtanIndex_exact : atIdx q11EdgeS004G027082F02AtanReduced = q11EdgeS004G027082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G027082F02AtanReduced = N3.frac (5329722035150000000000) (27077652092703027525101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (27077652092703027525101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27077652092703027525100 rfl
  have hInt12 : (1 : Int) * 27077652092703027525101 ≤ (5329722035150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15560124188496972474899 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G027082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27077652092703027525101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27077652092703027525100 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (5329722035150000000000 : Int) * 8 < (3 : Int) * 27077652092703027525101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38595179996909082575302 rfl
  have hBridge25 : q11EdgeS004G027082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G027082F02AtanIndex]
theorem q11EdgeS004G027082F02AtanRatio_exact : (q11EdgeS004G027082F02AtanReduced - (q11EdgeS004G027082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082F02AtanReduced * ((q11EdgeS004G027082F02AtanIndex : Rat) / 4)) = q11EdgeS004G027082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G027082F02AtanReduced = N3.frac (5329722035150000000000) (27077652092703027525101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G027082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G027082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G027082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108310608370812110100404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5329722035150000000000 : Int) * 4 - (1 : Int) * 27077652092703027525101) * (108310608370812110100404 : Int) = (-5758763952103027525101 : Int) * 27077652092703027525101 * 4 := rfl
  have hBridge16 : (q11EdgeS004G027082F02AtanReduced - ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5758763952103027525101) (108310608370812110100404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5329722035150000000000 : Int) * (1 : Int) * (27077652092703027525101 : Int) = (1332430508787500000000 : Int) * 27077652092703027525101 * 4 := rfl
  have hBridge22 : (q11EdgeS004G027082F02AtanReduced * ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1332430508787500000000) (27077652092703027525101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 27077652092703027525101 + (1332430508787500000000 : Int) * 1) * (27077652092703027525101 : Int) = (28410082601490527525101 : Int) * 1 * 27077652092703027525101 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082F02AtanReduced * ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (28410082601490527525101) (27077652092703027525101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (108310608370812110100404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (27077652092703027525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113640330405962110100404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28410082601490527525101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5758763952103027525101 : Int) * 27077652092703027525101 * (113640330405962110100404 : Int) = (-5758763952103027525101 : Int) * 108310608370812110100404 * (28410082601490527525101 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082F02AtanReduced - ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F02AtanReduced * ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5758763952103027525101) (113640330405962110100404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082F02AtanRatio = N3.frac (-5758763952103027525101) (113640330405962110100404) := rfl
  have hInt35 : (113640330405962110100404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (113640330405962110100404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5758763952103027525101 : Int) * 113640330405962110100404 = (-5758763952103027525101 : Int) * 113640330405962110100404 := rfl
  have hBridge38 : ((q11EdgeS004G027082F02AtanReduced - ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082F02AtanReduced * ((q11EdgeS004G027082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082F02AtanDown_exact : rdn q11EdgeS004G027082F02AtanRatio = q11EdgeS004G027082F02AtanDown := by
  have hBridge1 : q11EdgeS004G027082F02AtanRatio = N3.frac (-5758763952103027525101) (113640330405962110100404) := rfl
  have hInt2 : 0 < (113640330405962110100404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-55718140773 : Int) * 113640330405962110100404 ≤ (-5758763952103027525101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95078396496902027366916 rfl
  have hInt4 : (-5758763952103027525101 : Int) * 1099511627776 < ((-55718140773 : Int)+1) * 113640330405962110100404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18561933909060082733487 rfl
  have hBridge5 : (rdn q11EdgeS004G027082F02AtanRatio) = N3.frac (-55718140773) 1099511627776 := root129_rdn_cert (-55718140773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55718140773 : Int) * 1099511627776 = (-55718140773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082F02AtanRatio) = q11EdgeS004G027082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082F02AtanUp_exact : rup q11EdgeS004G027082F02AtanRatio = q11EdgeS004G027082F02AtanUp := by
  have hBridge1 : q11EdgeS004G027082F02AtanRatio = N3.frac (-5758763952103027525101) (113640330405962110100404) := rfl
  have hInt2 : 0 < (113640330405962110100404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-55718140772 : Int)-1) * 113640330405962110100404 < (-5758763952103027525101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95078396496902027366915 rfl
  have hInt4 : (-5758763952103027525101 : Int) * 1099511627776 ≤ (-55718140772 : Int) * 113640330405962110100404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18561933909060082733488 rfl
  have hBridge5 : (rup q11EdgeS004G027082F02AtanRatio) = N3.frac (-55718140772) 1099511627776 := root129_rup_cert (-55718140772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082F02AtanUp = N3.frac (-13929535193) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-55718140772 : Int) * 274877906944 = (-13929535193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082F02AtanRatio) = q11EdgeS004G027082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082F02AtanH0 : Rat := ((993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G027082F02AtanH1 : Rat := ((821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G027082F02AtanH2 : Rat := ((135798172718874791838847665245573162379502208540257459675570517578551601157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G027082F02AtanH3 : Rat := ((16044475417729099971112738362287154204420448943511 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G027082F02AtanH4 : Rat := ((13270243414860122316430175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082F02AtanP1 : Rat := ((3104511211199845037529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082F02AtanP2 : Rat := ((9637989860465528839982930514262967418425841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082F02AtanP3 : Rat := ((29921247575245664408139687914600598336973033350113667440748386889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082F02AtanP4 : Rat := ((92890848550436344078802810839957983628808442161802999532243479793178099340678416557281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082F02AtanP5 : Rat := ((288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082F02AtanP6 : Rat := ((895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082F02AtanH6_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 6 0 = q11EdgeS004G027082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082F02AtanH5_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 5 1 = q11EdgeS004G027082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3104511211199845037529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH6)) = q11EdgeS004G027082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 5 0 q11EdgeS004G027082F02AtanH6 q11EdgeS004G027082F02AtanH5 q11EdgeS004G027082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1fbdab27857cf1b0 : q11EdgeS004G027082F02AtanH4 = N3.frac (13270243414860122316430175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanH4_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 4 2 = q11EdgeS004G027082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH4 = N3.frac (13270243414860122316430175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fbdab27857cf1b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3104511211199845037529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3104511211199845037529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH5) = N3.frac (-3104511211199845037529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3104511211199845037529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270243414860122316430175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH5)) = N3.frac (13270243414860122316430175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270243414860122316430175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270243414860122316430175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH5)) = q11EdgeS004G027082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 4 1 q11EdgeS004G027082F02AtanH5 q11EdgeS004G027082F02AtanH4 q11EdgeS004G027082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_72b3ceb003fef666 : q11EdgeS004G027082F02AtanH3 = N3.frac (16044475417729099971112738362287154204420448943511) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanH3_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 3 3 = q11EdgeS004G027082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH3 = N3.frac (16044475417729099971112738362287154204420448943511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b3ceb003fef666
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH4 = N3.frac (13270243414860122316430175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1fbdab27857cf1b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3104511211199845037529 : Int) * (13270243414860122316430175 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4577513272976018446827828227422715970687004175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH4) = N3.frac (-4577513272976018446827828227422715970687004175) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4577513272976018446827828227422715970687004175 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16044475417729099971112738362287154204420448943511 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH4)) = N3.frac (16044475417729099971112738362287154204420448943511) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16044475417729099971112738362287154204420448943511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16044475417729099971112738362287154204420448943511 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH4)) = q11EdgeS004G027082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 3 2 q11EdgeS004G027082F02AtanH4 q11EdgeS004G027082F02AtanH3 q11EdgeS004G027082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_40464c6176eb5242 : q11EdgeS004G027082F02AtanH2 = N3.frac (135798172718874791838847665245573162379502208540257459675570517578551601157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanH2_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 2 4 = q11EdgeS004G027082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH2 = N3.frac (135798172718874791838847665245573162379502208540257459675570517578551601157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40464c6176eb5242
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH3 = N3.frac (16044475417729099971112738362287154204420448943511) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_72b3ceb003fef666
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3104511211199845037529 : Int) * (16044475417729099971112738362287154204420448943511 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-49810253812160307813248462326312667842810303833040019958631984196024319 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH3) = N3.frac (-49810253812160307813248462326312667842810303833040019958631984196024319) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-49810253812160307813248462326312667842810303833040019958631984196024319 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135798172718874791838847665245573162379502208540257459675570517578551601157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH3)) = N3.frac (135798172718874791838847665245573162379502208540257459675570517578551601157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135798172718874791838847665245573162379502208540257459675570517578551601157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135798172718874791838847665245573162379502208540257459675570517578551601157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH3)) = q11EdgeS004G027082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 2 3 q11EdgeS004G027082F02AtanH3 q11EdgeS004G027082F02AtanH2 q11EdgeS004G027082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85f9ee14e9caa017 : q11EdgeS004G027082F02AtanH1 = N3.frac (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanH1_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 1 5 = q11EdgeS004G027082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH1 = N3.frac (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85f9ee14e9caa017
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH2 = N3.frac (135798172718874791838847665245573162379502208540257459675570517578551601157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40464c6176eb5242
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3104511211199845037529 : Int) * (135798172718874791838847665245573162379502208540257459675570517578551601157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-421586949666199733492367038817743525309003640649336058195255230979872613183878670065683704821053 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH2) = N3.frac (-421586949666199733492367038817743525309003640649336058195255230979872613183878670065683704821053) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-421586949666199733492367038817743525309003640649336058195255230979872613183878670065683704821053 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH2)) = N3.frac (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH2)) = q11EdgeS004G027082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 1 4 q11EdgeS004G027082F02AtanH2 q11EdgeS004G027082F02AtanH1 q11EdgeS004G027082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3f437953c271706 : q11EdgeS004G027082F02AtanH0 = N3.frac (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanH0_exact : hsum (-q11EdgeS004G027082F02AtanDown ^ 2) 0 6 = q11EdgeS004G027082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge8 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (-3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082F02AtanH0 = N3.frac (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f437953c271706
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082F02AtanH1 = N3.frac (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85f9ee14e9caa017
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3104511211199845037529 : Int) * (821090247980551782521606255758824333546114230185363308255025253318614976585994975748643352356118601 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-849694626754161310075576586057053901369666144802512203523096540326826755685341749863822009218162178957526901129873325643 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH1) = N3.frac (-849694626754161310075576586057053901369666144802512203523096540326826755685341749863822009218162178957526901129873325643) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-849694626754161310075576586057053901369666144802512203523096540326826755685341749863822009218162178957526901129873325643 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH1)) = N3.frac (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082F02AtanDown ^ 2)) * q11EdgeS004G027082F02AtanH1)) = q11EdgeS004G027082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082F02AtanDown ^ 2) 0 5 q11EdgeS004G027082F02AtanH1 q11EdgeS004G027082F02AtanH0 q11EdgeS004G027082F02AtanH1_exact hBridge33
theorem q11EdgeS004G027082F02AtanP0_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_da36732d723a746a : q11EdgeS004G027082F02AtanP1 = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP1_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP1 = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da36732d723a746a
  have hBridge2 : q11EdgeS004G027082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP0 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3104511211199845037529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3104511211199845037529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP0 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 0 q11EdgeS004G027082F02AtanP0 q11EdgeS004G027082F02AtanP1 q11EdgeS004G027082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcc83ee64b2e428c : q11EdgeS004G027082F02AtanP2 = N3.frac (9637989860465528839982930514262967418425841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP2_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP2 = N3.frac (9637989860465528839982930514262967418425841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc83ee64b2e428c
  have hBridge2 : q11EdgeS004G027082F02AtanP1 = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_da36732d723a746a
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3104511211199845037529 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9637989860465528839982930514262967418425841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP1 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (9637989860465528839982930514262967418425841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9637989860465528839982930514262967418425841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9637989860465528839982930514262967418425841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP1 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 1 q11EdgeS004G027082F02AtanP1 q11EdgeS004G027082F02AtanP2 q11EdgeS004G027082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16fd767b1d1f98f7 : q11EdgeS004G027082F02AtanP3 = N3.frac (29921247575245664408139687914600598336973033350113667440748386889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP3_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP3 = N3.frac (29921247575245664408139687914600598336973033350113667440748386889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16fd767b1d1f98f7
  have hBridge2 : q11EdgeS004G027082F02AtanP2 = N3.frac (9637989860465528839982930514262967418425841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc83ee64b2e428c
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9637989860465528839982930514262967418425841 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (29921247575245664408139687914600598336973033350113667440748386889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP2 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (29921247575245664408139687914600598336973033350113667440748386889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29921247575245664408139687914600598336973033350113667440748386889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (29921247575245664408139687914600598336973033350113667440748386889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP2 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 2 q11EdgeS004G027082F02AtanP2 q11EdgeS004G027082F02AtanP3 q11EdgeS004G027082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f9170ab5113c07c1 : q11EdgeS004G027082F02AtanP4 = N3.frac (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP4_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP4 = N3.frac (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9170ab5113c07c1
  have hBridge2 : q11EdgeS004G027082F02AtanP3 = N3.frac (29921247575245664408139687914600598336973033350113667440748386889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16fd767b1d1f98f7
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29921247575245664408139687914600598336973033350113667440748386889 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP3 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP3 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 3 q11EdgeS004G027082F02AtanP3 q11EdgeS004G027082F02AtanP4 q11EdgeS004G027082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72b4cf435e294ec1 : q11EdgeS004G027082F02AtanP5 = N3.frac (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP5_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP5 = N3.frac (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72b4cf435e294ec1
  have hBridge2 : q11EdgeS004G027082F02AtanP4 = N3.frac (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9170ab5113c07c1
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92890848550436344078802810839957983628808442161802999532243479793178099340678416557281 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP4 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP4 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 4 q11EdgeS004G027082F02AtanP4 q11EdgeS004G027082F02AtanP5 q11EdgeS004G027082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1ff19f361149312 : q11EdgeS004G027082F02AtanP6 = N3.frac (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanP6_exact : (q11EdgeS004G027082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G027082F02AtanP6 = N3.frac (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1ff19f361149312
  have hBridge2 : q11EdgeS004G027082F02AtanP5 = N3.frac (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72b4cf435e294ec1
  have hBridge3 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-55718140773 : Int) * (-55718140773 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3104511211199845037529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082F02AtanDown ^ 2) = (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanDown) := pow_two q11EdgeS004G027082F02AtanDown
  have hBridge10 : (q11EdgeS004G027082F02AtanDown ^ 2) = N3.frac (3104511211199845037529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (288380680742696504249159400142715791610292362513844878750655185331399338387641082968725656490501116423198649 : Int) * (3104511211199845037529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082F02AtanP5 * (q11EdgeS004G027082F02AtanDown ^ 2)) = N3.frac (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082F02AtanP5 * (q11EdgeS004G027082F02AtanDown ^ 2)) = q11EdgeS004G027082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082F02AtanDown ^ 2) 5 q11EdgeS004G027082F02AtanP5 q11EdgeS004G027082F02AtanP6 q11EdgeS004G027082F02AtanP5_exact hBridge19
def q11EdgeS004G027082F02AtanSeries : QI := ⟨((-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213 : Rat) / (5005 * 2 ^ 520)), ((-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G027082F02AtanShifted : QI := ⟨((318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082F02AtanPositive : QI := ⟨((2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G027082F02AtanValue : QI := ⟨((378355614267 : Rat) / 274877906944), ((756711228535 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_97ed77e31ba1ca5a : q11EdgeS004G027082F02AtanSeries.lo = N3.frac (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e9f53bef2a523b2 : q11EdgeS004G027082F02AtanSeries.hi = N3.frac (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanSeries_exact : atser q11EdgeS004G027082F02AtanRatio = q11EdgeS004G027082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082F02AtanRatio q11EdgeS004G027082F02AtanDown q11EdgeS004G027082F02AtanUp q11EdgeS004G027082F02AtanH0 q11EdgeS004G027082F02AtanP6 q11EdgeS004G027082F02AtanSeries
    q11EdgeS004G027082F02AtanDown_exact q11EdgeS004G027082F02AtanUp_exact q11EdgeS004G027082F02AtanH0_exact q11EdgeS004G027082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02AtanDown = N3.frac (-55718140773) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082F02AtanUp = N3.frac (-13929535193) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G027082F02AtanH0 = N3.frac (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b3f437953c271706
  have hBridge7 : q11EdgeS004G027082F02AtanP6 = N3.frac (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a1ff19f361149312
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-55718140773 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55718140772 rfl
  have hBridge11 : q11EdgeS004G027082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-55718140773 : Int) * (993316508436705645707453304635102517715567064094448540236280755727822507720798518182549639003634902923865194308377911624117 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-55345749049221207327891746402982695479362692050736797532689445829593640557945331216065100898064860979808110197749198853156304067822441 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) = N3.frac (-55345749049221207327891746402982695479362692050736797532689445829593640557945331216065100898064860979808110197749198853156304067822441) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G027082F02AtanDown) = N3.frac (55718140773) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-55718140773) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (55718140773 : Int) * (895281056459144551777687245553426543329116547742247389325586099032621136488306357002753865533762812498485784344164471255627098321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) = N3.frac (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat)) = N3.frac (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-55345749049221207327891746402982695479362692050736797532689445829593640557945331216065100898064860979808110197749198853156304067822441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) - (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat))) = N3.frac (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-55345749049221207327891746402982695479362692050736797532689445829593640557945331216065100898064860979808110197749198853156304067822441 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49883395935190777059105165348112438433726499876826315357834743796631503602030700467830234228480109171183034781427475490486142732642989942133 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-869815765409699289549450292667410826790153255254384380170803506807500120468467452715017536107562827618646710247758426752494606447768805833915064867048955521803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) + (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat))) = N3.frac (-869815765409699289549450292667410826790153255254384380170803506807500120468467452715017536107562827618646710247758426752494606447768805833915064867048955521803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-13929535193 : Int) * 1099511627776 - (-55718140773 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G027082F02AtanUp - q11EdgeS004G027082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-869815765409699289549450292667410826790153255254384380170803506807500120468467452715017536107562827618646710247758426752494606447768805833915064867048955521803 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) + (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F02AtanUp - q11EdgeS004G027082F02AtanDown)) = N3.frac (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G027082F02AtanSeries.lo = N3.frac (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97ed77e31ba1ca5a
  have hBridge53 : q11EdgeS004G027082F02AtanSeries.hi = N3.frac (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e9f53bef2a523b2
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) - (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat))) = q11EdgeS004G027082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G027082F02AtanDown * q11EdgeS004G027082F02AtanH0) + (((-q11EdgeS004G027082F02AtanDown) * q11EdgeS004G027082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G027082F02AtanUp - q11EdgeS004G027082F02AtanDown)) = q11EdgeS004G027082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5934f507283f1062 : q11EdgeS004G027082F02AtanShifted.lo = N3.frac (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a9fd2f2ebf55d2c : q11EdgeS004G027082F02AtanShifted.hi = N3.frac (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanShifted_exact : atanS q11EdgeS004G027082F02AtanReduced = q11EdgeS004G027082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082F02AtanReduced q11EdgeS004G027082F02AtanRatio q11EdgeS004G027082F02AtanIndex q11EdgeS004G027082F02AtanSeries q11EdgeS004G027082F02AtanShifted
    q11EdgeS004G027082F02AtanIndex_exact q11EdgeS004G027082F02AtanRatio_exact q11EdgeS004G027082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G027082F02AtanSeries.lo = N3.frac (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97ed77e31ba1ca5a
  have hBridge9 : q11EdgeS004G027082F02AtanSeries.hi = N3.frac (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9e9f53bef2a523b2
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-869815765409699327959665162764309162301130573300961974140208411963762946001220176121275309671202187847927066177442488563431388146924933508244969002151210964213 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G027082F02AtanSeries.lo) = N3.frac (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-869815765394074938055118751549345932655038457894112646466765326197450039885542467162224609178860695572813932932103492962231966300177088715640226999090973190923 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G027082F02AtanSeries.hi) = N3.frac (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G027082F02AtanShifted.lo = N3.frac (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5934f507283f1062
  have hBridge21 : q11EdgeS004G027082F02AtanShifted.hi = N3.frac (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a9fd2f2ebf55d2c
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G027082F02AtanSeries.lo) = q11EdgeS004G027082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G027082F02AtanSeries.hi) = q11EdgeS004G027082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G027082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d511c7605fda8760 : q11EdgeS004G027082F02AtanPositive.lo = N3.frac (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c6f1144c926fe21 : q11EdgeS004G027082F02AtanPositive.hi = N3.frac (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082F02AtanPositive_exact : atanP q11EdgeS004G027082F02AtanMagnitude = q11EdgeS004G027082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082F02AtanMagnitude q11EdgeS004G027082F02AtanReduced q11EdgeS004G027082F02AtanShifted q11EdgeS004G027082F02AtanPositive
    q11EdgeS004G027082F02AtanReduced_exact q11EdgeS004G027082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02AtanMagnitude = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (1 : Int) * 5329722035150000000000 < (27077652092703027525101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21747930057553027525100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G027082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G027082F02AtanShifted.lo = N3.frac (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5934f507283f1062
  have hBridge24 : q11EdgeS004G027082F02AtanShifted.hi = N3.frac (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a9fd2f2ebf55d2c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (318404287388564865298088300573052097195456796780619055368787014643102130687163911507683148801234623107806984282524772227691311788851095932321033584309964338534780489693892837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F02AtanShifted.hi) = N3.frac (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (318404287387074807358663335334107382528176930666360127000611831399967617815450559440472537064436645582478677679393518446481290780811411018010526996995471199690106092073021211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F02AtanShifted.lo) = N3.frac (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G027082F02AtanPositive.lo = N3.frac (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d511c7605fda8760
  have hBridge46 : q11EdgeS004G027082F02AtanPositive.hi = N3.frac (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c6f1144c926fe21
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G027082F02AtanShifted.hi) = q11EdgeS004G027082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G027082F02AtanShifted.lo) = q11EdgeS004G027082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G027082F02AtanValue_exact : atanI q11EdgeS004G027082F02AtanArgument = q11EdgeS004G027082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082F02AtanArgument q11EdgeS004G027082F02AtanMagnitude q11EdgeS004G027082F02AtanPositive q11EdgeS004G027082F02AtanValue
    q11EdgeS004G027082F02AtanMagnitude_exact q11EdgeS004G027082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02AtanArgument = N3.frac (27077652092703027525101) (5329722035150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt7 : (0 : Int) * 5329722035150000000000 ≤ (27077652092703027525101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27077652092703027525101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G027082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082F02AtanPositive.lo = N3.frac (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d511c7605fda8760
  have hBridge10 : q11EdgeS004G027082F02AtanPositive.hi = N3.frac (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c6f1144c926fe21
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1513422457068 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 773768614277789962297468984340142221034911071597145873054071114306580003627393525713955542984417396997992371462677277199216260184096813462767514291253841430328577462766665728 rfl
  have hInt13 : (2255081599107045904698908213634214398018924626989595006618744354987188664222247383226606400943197304835157107495014460484556378817785803557357163302202807232963543924988997403 : Int) * 1099511627776 < ((1513422457068 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 864563384974229043644132458922071154649518272447408054082316215425534961473146089005121138224697633656026413943166538340896976717118825760423413767228846569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS004G027082F02AtanPositive.lo) = N3.frac (1513422457068) 1099511627776 := root129_rdn_cert (1513422457068 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1513422457070 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 773772654490292308315666711757374775177995743043404739144027908144549692387867014046672325092412481942417145628960286220282198259240297400005197737657723779257458715938258943 rfl
  have hInt17 : (2255081599108535962646524838869419207715912500320165001865341684950545946729642671942477587505497980434080797504191289419036493752854707549368236074023378567924172962902282469 : Int) * 1099511627776 ≤ (1513422457070 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 864559344761726697625934731504838600506433601001149187992359421587565272712672600672404356116702548711601639776883529319831038641975341823185730320824964220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS004G027082F02AtanPositive.hi) = N3.frac (1513422457070) 1099511627776 := root129_rup_cert (1513422457070 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G027082F02AtanValue.lo = N3.frac (378355614267) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G027082F02AtanValue.hi = N3.frac (756711228535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1513422457068 : Int) * 274877906944 = (378355614267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G027082F02AtanPositive.lo) = q11EdgeS004G027082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1513422457070 : Int) * 549755813888 = (756711228535 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G027082F02AtanPositive.hi) = q11EdgeS004G027082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G027082F02 : EV := ⟨⟨((479058004363 : Rat) / 137438953472), ((3832464034929 : Rat) / 1099511627776)⟩, ⟨((1662636263589 : Rat) / 1099511627776), ((831318131797 : Rat) / 549755813888)⟩, ⟨((378355614267 : Rat) / 274877906944), ((756711228535 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082F02AtU_exact : edge q11EdgeS004G027082F02U q11EdgeS004G027082Y = q11EdgeS004G027082F02 := by
  refine q11Edge082_exact q11EdgeS004G027082F02U q11EdgeS004G027082Y q11EdgeS004G027082F02LogArgument q11EdgeS004G027082F02AtanArgument q11EdgeS004G027082F02LogValue q11EdgeS004G027082F02AtanValue q11EdgeS004G027082F02
    q11EdgeS004G027082F02LogArgument_exact q11EdgeS004G027082F02AtanArgument_exact q11EdgeS004G027082F02LogValue_exact q11EdgeS004G027082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082F02U = N3.frac (27077652092703027525101) (6083348409525503245000) := rfl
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
  have hInt18 : (0 : Int) * 6083348409525503245000 ≤ (27077652092703027525101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27077652092703027525101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G027082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082F02LogValue.lo = N3.frac (1662636263589) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G027082F02LogValue.hi = N3.frac (831318131797) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1662636263589 : Int) * (1099511627776 : Int) = (1662636263589 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) = N3.frac (1662636263589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (831318131797 : Int) * (549755813888 : Int) = (831318131797 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) = N3.frac (831318131797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082F02AtanValue.lo = N3.frac (378355614267) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G027082F02AtanValue.hi = N3.frac (756711228535) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1662636263589 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (563124635813 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) - (1 : Rat)) = N3.frac (563124635813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (27077652092703027525101 : Int) * (563124635813 : Int) * (6688712312085926736695520133120000 : Int) = (15248092973374509689835015341042113 : Int) * 6083348409525503245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) - (1 : Rat))) = N3.frac (15248092973374509689835015341042113) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (378355614267 : Int) * (2612778246908565131521687552 : Int) = (3150828522627411899195390625 : Int) * 1216669681905100649 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.lo) = N3.frac (3150828522627411899195390625) (2612778246908565131521687552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2612778246908565131521687552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6688712312085926736695520133120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15248092973374509689835015341042113 : Int) * 2612778246908565131521687552 + (3150828522627411899195390625 : Int) * 6688712312085926736695520133120000) * (6688712312085926736695520133120000 : Int) = (23314213991300684151775215341042113 : Int) * 6688712312085926736695520133120000 * 2612778246908565131521687552 := rfl
  have hBridge57 : ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.lo)) = N3.frac (23314213991300684151775215341042113) (6688712312085926736695520133120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((831318131797 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (281562317909 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) - (1 : Rat)) = N3.frac (281562317909) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (27077652092703027525101 : Int) * (281562317909 : Int) * (3344356156042963368347760066560000 : Int) = (7624046486754948975149265239333809 : Int) * 6083348409525503245000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) - (1 : Rat))) = N3.frac (7624046486754948975149265239333809) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (756711228535 : Int) * (5225556493817130263043375104 : Int) = (6301657045263151489070703125 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.hi) = N3.frac (6301657045263151489070703125) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3344356156042963368347760066560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7624046486754948975149265239333809 : Int) * 5225556493817130263043375104 + (6301657045263151489070703125 : Int) * 3344356156042963368347760066560000) * (3344356156042963368347760066560000 : Int) = (11657106995723365928154515239333809 : Int) * 3344356156042963368347760066560000 * 5225556493817130263043375104 := rfl
  have hBridge77 : ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.hi)) = N3.frac (11657106995723365928154515239333809) (3344356156042963368347760066560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6688712312085926736695520133120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3832464034904 : Int) * 6688712312085926736695520133120000 ≤ (23314213991300684151775215341042113 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4115469110566170604098238376050688 rfl
  have hInt80 : (23314213991300684151775215341042113 : Int) * 1099511627776 < ((3832464034904 : Int)+1) * 6688712312085926736695520133120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2573243201519756132597281757069311 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.lo))) = N3.frac (3832464034904) 1099511627776 := root129_rdn_cert (3832464034904 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3344356156042963368347760066560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3832464034929 : Int)-1) * 3344356156042963368347760066560000 < (11657106995723365928154515239333809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2083761482713653064747110612598783 rfl
  have hInt84 : (11657106995723365928154515239333809 : Int) * 1099511627776 ≤ (3832464034929 : Int) * 3344356156042963368347760066560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1260594673329310303600649453961216 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.hi))) = N3.frac (3832464034929) 1099511627776 := root129_rup_cert (3832464034929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082F02.g.lo = N3.frac (479058004363) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3832464034904 : Int) * 137438953472 = (479058004363 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.lo))) = q11EdgeS004G027082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082F02.g.hi = N3.frac (3832464034929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3832464034929 : Int) * 1099511627776 = (3832464034929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082F02AtanValue.hi))) = q11EdgeS004G027082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082F02.l.lo = N3.frac (1662636263589) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1662636263589 : Int) * 1099511627776 = (1662636263589 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.lo) = q11EdgeS004G027082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082F02.l.hi = N3.frac (831318131797) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (831318131797 : Int) * 549755813888 = (831318131797 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082F02LogValue.hi) = q11EdgeS004G027082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082F02.a.lo = N3.frac (378355614267) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (378355614267 : Int) * 274877906944 = (378355614267 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G027082F02AtanValue.lo = q11EdgeS004G027082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082F02.a.hi = N3.frac (756711228535) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (756711228535 : Int) * 549755813888 = (756711228535 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082F02AtanValue.hi = q11EdgeS004G027082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082F02_exact : edge (q11EdgeS004G027082X + frequencyEdge 2) q11EdgeS004G027082Y = q11EdgeS004G027082F02 := by
  rw [q11EdgeS004G027082F02U_exact]
  exact q11EdgeS004G027082F02AtU_exact

end Li2Lean.P0.Q11Data
end
