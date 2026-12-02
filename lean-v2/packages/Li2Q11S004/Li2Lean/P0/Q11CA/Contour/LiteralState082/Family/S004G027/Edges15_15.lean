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
def q11EdgeS004G027082E2U : Rat := ((-297415750161737077399 : Rat) / 6083348409525503245000)
def q11EdgeS004G027082E2LogArgument : Rat := ((28494393100407726643903522150705570116605201 : Rat) / 37007127871676469940066328070505530025000000)
def q11EdgeS004G027082E2AtanArgument : Rat := ((-297415750161737077399 : Rat) / 5329722035150000000000)
theorem q11EdgeS004G027082E2U_exact : q11EdgeS004G027082X - 2 = q11EdgeS004G027082E2U := by
  have hBridge1 : q11EdgeS004G027082X = N3.frac (11869281068889269412601) (6083348409525503245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11869281068889269412601 : Int) * 1 - (2 : Int) * 6083348409525503245000) * (6083348409525503245000 : Int) = (-297415750161737077399 : Int) * 6083348409525503245000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082X - (2 : Rat)) = N3.frac (-297415750161737077399) (6083348409525503245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G027082E2U = N3.frac (-297415750161737077399) (6083348409525503245000) := rfl
  have hInt9 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-297415750161737077399 : Int) * 6083348409525503245000 = (-297415750161737077399 : Int) * 6083348409525503245000 := rfl
  have hBridge12 : (q11EdgeS004G027082X - (2 : Rat)) = q11EdgeS004G027082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G027082E2LogArgument_exact : q11EdgeS004G027082E2U ^ 2 + q11EdgeS004G027082Y ^ 2 = q11EdgeS004G027082E2LogArgument := by
  have hBridge1 : q11EdgeS004G027082E2U = N3.frac (-297415750161737077399) (6083348409525503245000) := rfl
  have hInt2 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-297415750161737077399 : Int) * (-297415750161737077399 : Int) * (37007127871676469940066328070505530025000000 : Int) = (88456128444268808381022150705570116605201 : Int) * 6083348409525503245000 * 6083348409525503245000 := rfl
  have hBridge6 : (q11EdgeS004G027082E2U * q11EdgeS004G027082E2U) = N3.frac (88456128444268808381022150705570116605201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2U ^ 2) = (q11EdgeS004G027082E2U * q11EdgeS004G027082E2U) := pow_two q11EdgeS004G027082E2U
  have hBridge8 : (q11EdgeS004G027082E2U ^ 2) = N3.frac (88456128444268808381022150705570116605201) (37007127871676469940066328070505530025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((88456128444268808381022150705570116605201 : Int) * 1480285114867058797602653122820221201 + (1136237478878538313420900000000000000 : Int) * 37007127871676469940066328070505530025000000) * (37007127871676469940066328070505530025000000 : Int) = (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 * 1480285114867058797602653122820221201 := rfl
  have hBridge21 : ((q11EdgeS004G027082E2U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G027082E2LogArgument = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := rfl
  have hInt23 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 = (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 := rfl
  have hBridge26 : ((q11EdgeS004G027082E2U ^ 2) + (q11EdgeS004G027082Y ^ 2)) = q11EdgeS004G027082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G027082E2AtanArgument_exact : q11EdgeS004G027082E2U / q11EdgeS004G027082Y = q11EdgeS004G027082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G027082E2U = N3.frac (-297415750161737077399) (6083348409525503245000) := rfl
  have hBridge2 : q11EdgeS004G027082Y = N3.frac (1065944407030000000) (1216669681905100649) := rfl
  have hInt3 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1065944407030000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-297415750161737077399 : Int) * 1216669681905100649 * (5329722035150000000000 : Int) = (-297415750161737077399 : Int) * 6083348409525503245000 * (1065944407030000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G027082E2U / q11EdgeS004G027082Y) = N3.frac (-297415750161737077399) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G027082E2AtanArgument = N3.frac (-297415750161737077399) (5329722035150000000000) := rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-297415750161737077399 : Int) * 5329722035150000000000 = (-297415750161737077399 : Int) * 5329722035150000000000 := rfl
  have hBridge13 : (q11EdgeS004G027082E2U / q11EdgeS004G027082Y) = q11EdgeS004G027082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G027082E2LogK : Int := 0
def q11EdgeS004G027082E2LogDown : Rat := ((423295704667 : Rat) / 549755813888)
def q11EdgeS004G027082E2LogUp : Rat := ((846591409335 : Rat) / 1099511627776)
def q11EdgeS004G027082E2LogY : Rat := ((-126460109221 : Rat) / 973051518555)
theorem q11EdgeS004G027082E2LogK_exact : logRed q11EdgeS004G027082E2LogArgument = q11EdgeS004G027082E2LogK := by
  have hBridge1 : q11EdgeS004G027082E2LogArgument = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := rfl
  have hInt2 : (37007127871676469940066328070505530025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8183574132774167420889221951621246667434801 : Int) * 28494393100407726643903522150705570116605201 + (-6301109859543168054120668134656250454349405 : Int) * 37007127871676469940066328070505530025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G027082E2LogArgument.num = (28494393100407726643903522150705570116605201 : Int) ∧ q11EdgeS004G027082E2LogArgument.den = (37007127871676469940066328070505530025000000 : Nat) := N3.canonical hInt2 (8183574132774167420889221951621246667434801) (-6301109859543168054120668134656250454349405) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 28494393100407726643903522150705570116605201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28494393100407726643903522150705570116605201 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28494393100407726643903522150705570116605201 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 37007127871676469940066328070505530025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (37007127871676469940066328070505530025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 37007127871676469940066328070505530025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28494393100407726643903522150705570116605201 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G027082E2LogArgument / pow2z (0 : Int)) = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28494393100407726643903522150705570116605201 : Int) * 3 ≤ (4 : Int) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62545332185482699828554745829905409750184397 rfl
  have hBridge42 : (q11EdgeS004G027082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt45 : (2 : Int) * 37007127871676469940066328070505530025000000 ≤ (28494393100407726643903522150705570116605201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11468923557870240051577910311105650299815603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G027082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G027082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G027082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28494393100407726643903522150705570116605201 : Int) - (Nat.log2 37007127871676469940066328070505530025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G027082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G027082E2LogDown_exact : rdn (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK) = q11EdgeS004G027082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G027082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G027082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogArgument = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28494393100407726643903522150705570116605201 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK) = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (846591409334 : Int) * 37007127871676469940066328070505530025000000 ≤ (28494393100407726643903522150705570116605201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32388343679167951974272204113284425307662976 rfl
  have hInt18 : (28494393100407726643903522150705570116605201 : Int) * 1099511627776 < ((846591409334 : Int)+1) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4618784192508517965794123957221104717337023 rfl
  have hBridge19 : (rdn (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK)) = N3.frac (846591409334) 1099511627776 := root129_rdn_cert (846591409334 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082E2LogDown = N3.frac (423295704667) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846591409334 : Int) * 549755813888 = (423295704667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK)) = q11EdgeS004G027082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082E2LogUp_exact : rup (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK) = q11EdgeS004G027082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G027082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G027082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G027082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogArgument = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := rfl
  have hInt10 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37007127871676469940066328070505530025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28494393100407726643903522150705570116605201 : Int) * 1 * (37007127871676469940066328070505530025000000 : Int) = (28494393100407726643903522150705570116605201 : Int) * 37007127871676469940066328070505530025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK) = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (37007127871676469940066328070505530025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((846591409335 : Int)-1) * 37007127871676469940066328070505530025000000 < (28494393100407726643903522150705570116605201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32388343679167951974272204113284425307662975 rfl
  have hInt18 : (28494393100407726643903522150705570116605201 : Int) * 1099511627776 ≤ (846591409335 : Int) * 37007127871676469940066328070505530025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4618784192508517965794123957221104717337024 rfl
  have hBridge19 : (rup (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK)) = N3.frac (846591409335) 1099511627776 := root129_rup_cert (846591409335 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G027082E2LogUp = N3.frac (846591409335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (846591409335 : Int) * 1099511627776 = (846591409335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G027082E2LogArgument / pow2z q11EdgeS004G027082E2LogK)) = q11EdgeS004G027082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G027082E2LogY_exact : logCoordinate q11EdgeS004G027082E2LogDown = q11EdgeS004G027082E2LogY := by
  have hBridge1 : q11EdgeS004G027082E2LogDown = N3.frac (423295704667) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((423295704667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-126460109221 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G027082E2LogDown - (1 : Rat)) = N3.frac (-126460109221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((423295704667 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (973051518555 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G027082E2LogDown + (1 : Rat)) = N3.frac (973051518555) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-126460109221 : Int) * 549755813888 * (973051518555 : Int) = (-126460109221 : Int) * 549755813888 * (973051518555 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G027082E2LogDown - (1 : Rat)) / (q11EdgeS004G027082E2LogDown + (1 : Rat))) = N3.frac (-126460109221) (973051518555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G027082E2LogDown = ((q11EdgeS004G027082E2LogDown - (1 : Rat)) / (q11EdgeS004G027082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G027082E2LogDown = N3.frac (-126460109221) (973051518555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt23 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-126460109221 : Int) * 973051518555 = (-126460109221 : Int) * 973051518555 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G027082E2LogDown = q11EdgeS004G027082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G027082E2LogH0 : Rat := ((58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732 : Rat) / 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125)
def q11EdgeS004G027082E2LogH1 : Rat := ((20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927 : Rat) / 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125)
def q11EdgeS004G027082E2LogH2 : Rat := ((13231614595907136244960590652290928444280422822561160585876739940057903072 : Rat) / 65359050394468933116933329112059862674447040399452178426199132899056203125)
def q11EdgeS004G027082E2LogH3 : Rat := ((9992679210675579008833391137343759090074138580167 : Rat) / 69029394538296691764089017757071777487865446848125)
def q11EdgeS004G027082E2LogH4 : Rat := ((1173227918711310205023316 : Rat) / 10415121835384106602168275)
def q11EdgeS004G027082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082E2LogP1 : Rat := ((15992159224187249226841 : Rat) / 946829257762191509288025)
def q11EdgeS004G027082E2LogP2 : Rat := ((255749156651757321076459395335720552274839281 : Rat) / 896485643354502490442714516325607499842408400625)
def q11EdgeS004G027082E2LogP3 : Rat := ((4089981234626510629910709079035134422370789225804775123104786341321 : Rat) / 848818836291804326193939339117660554213597927265612706833754972715015625)
def q11EdgeS004G027082E2LogP4 : Rat := ((65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961 : Rat) / 803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625)
def q11EdgeS004G027082E2LogP5 : Rat := ((1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201 : Rat) / 760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625)
def q11EdgeS004G027082E2LogP6 : Rat := ((16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041 : Rat) / 720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625)
theorem q11EdgeS004G027082E2LogH6_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 6 0 = q11EdgeS004G027082E2LogH6 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G027082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G027082E2LogH5_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 5 1 = q11EdgeS004G027082E2LogH5 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 946829257762191509288025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH6)) = q11EdgeS004G027082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 5 0 q11EdgeS004G027082E2LogH6 q11EdgeS004G027082E2LogH5 q11EdgeS004G027082E2LogH6_exact hBridge32
theorem q11EdgeS004G027082E2LogH4_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 4 2 = q11EdgeS004G027082E2LogH4 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH4 = N3.frac (1173227918711310205023316) (10415121835384106602168275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (1 : Int) * (10415121835384106602168275 : Int) = (15992159224187249226841 : Int) * 946829257762191509288025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH5) = N3.frac (15992159224187249226841) (10415121835384106602168275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10415121835384106602168275 + (15992159224187249226841 : Int) * 9) * (10415121835384106602168275 : Int) = (1173227918711310205023316 : Int) * 9 * 10415121835384106602168275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH5)) = N3.frac (1173227918711310205023316) (10415121835384106602168275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1173227918711310205023316 : Int) * 10415121835384106602168275 = (1173227918711310205023316 : Int) * 10415121835384106602168275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH5)) = q11EdgeS004G027082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 4 1 q11EdgeS004G027082E2LogH5 q11EdgeS004G027082E2LogH4 q11EdgeS004G027082E2LogH5_exact hBridge32
theorem q11EdgeS004G027082E2LogH3_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 3 3 = q11EdgeS004G027082E2LogH3 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH3 = N3.frac (9992679210675579008833391137343759090074138580167) (69029394538296691764089017757071777487865446848125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH4 = N3.frac (1173227918711310205023316) (10415121835384106602168275) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10415121835384106602168275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9861342076899527394869859679581682498266492406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (1173227918711310205023316 : Int) * (9861342076899527394869859679581682498266492406875 : Int) = (18762447682293087709075922537439513115378024756 : Int) * 946829257762191509288025 * 10415121835384106602168275 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH4) = N3.frac (18762447682293087709075922537439513115378024756) (9861342076899527394869859679581682498266492406875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9861342076899527394869859679581682498266492406875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69029394538296691764089017757071777487865446848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9861342076899527394869859679581682498266492406875 + (18762447682293087709075922537439513115378024756 : Int) * 7) * (69029394538296691764089017757071777487865446848125 : Int) = (9992679210675579008833391137343759090074138580167 : Int) * 7 * 9861342076899527394869859679581682498266492406875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH4)) = N3.frac (9992679210675579008833391137343759090074138580167) (69029394538296691764089017757071777487865446848125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69029394538296691764089017757071777487865446848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69029394538296691764089017757071777487865446848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9992679210675579008833391137343759090074138580167 : Int) * 69029394538296691764089017757071777487865446848125 = (9992679210675579008833391137343759090074138580167 : Int) * 69029394538296691764089017757071777487865446848125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH4)) = q11EdgeS004G027082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 3 2 q11EdgeS004G027082E2LogH4 q11EdgeS004G027082E2LogH3 q11EdgeS004G027082E2LogH4_exact hBridge32
theorem q11EdgeS004G027082E2LogH2_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 2 4 = q11EdgeS004G027082E2LogH2 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH2 = N3.frac (13231614595907136244960590652290928444280422822561160585876739940057903072) (65359050394468933116933329112059862674447040399452178426199132899056203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH3 = N3.frac (9992679210675579008833391137343759090074138580167) (69029394538296691764089017757071777487865446848125) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69029394538296691764089017757071777487865446848125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (9992679210675579008833391137343759090074138580167 : Int) * (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) = (159804517013349621573924829878955909391014742670724900636913360246662447 : Int) * 946829257762191509288025 * 69029394538296691764089017757071777487865446848125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH3) = N3.frac (159804517013349621573924829878955909391014742670724900636913360246662447) (65359050394468933116933329112059862674447040399452178426199132899056203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65359050394468933116933329112059862674447040399452178426199132899056203125 + (159804517013349621573924829878955909391014742670724900636913360246662447 : Int) * 5) * (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) = (13231614595907136244960590652290928444280422822561160585876739940057903072 : Int) * 5 * 65359050394468933116933329112059862674447040399452178426199132899056203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH3)) = N3.frac (13231614595907136244960590652290928444280422822561160585876739940057903072) (65359050394468933116933329112059862674447040399452178426199132899056203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13231614595907136244960590652290928444280422822561160585876739940057903072 : Int) * 65359050394468933116933329112059862674447040399452178426199132899056203125 = (13231614595907136244960590652290928444280422822561160585876739940057903072 : Int) * 65359050394468933116933329112059862674447040399452178426199132899056203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH3)) = q11EdgeS004G027082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 2 3 q11EdgeS004G027082E2LogH3 q11EdgeS004G027082E2LogH2 q11EdgeS004G027082E2LogH3_exact hBridge32
theorem q11EdgeS004G027082E2LogH1_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 1 5 = q11EdgeS004G027082E2LogH1 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH1 = N3.frac (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927) (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH2 = N3.frac (13231614595907136244960590652290928444280422822561160585876739940057903072) (65359050394468933116933329112059862674447040399452178426199132899056203125) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65359050394468933116933329112059862674447040399452178426199132899056203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (13231614595907136244960590652290928444280422822561160585876739940057903072 : Int) * (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) = (211602087410826951150212935221425866633879302101031143689691099010587263844884203163003718755552 : Int) * 946829257762191509288025 * 65359050394468933116933329112059862674447040399452178426199132899056203125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH2) = N3.frac (211602087410826951150212935221425866633879302101031143689691099010587263844884203163003718755552) (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 + (211602087410826951150212935221425866633879302101031143689691099010587263844884203163003718755552 : Int) * 3) * (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) = (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927 : Int) * 3 * 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH2)) = N3.frac (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927) (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927 : Int) * 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 = (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927 : Int) * 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH2)) = q11EdgeS004G027082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 1 4 q11EdgeS004G027082E2LogH2 q11EdgeS004G027082E2LogH1 q11EdgeS004G027082E2LogH2_exact hBridge32
theorem q11EdgeS004G027082E2LogH0_exact : hsum (q11EdgeS004G027082E2LogY ^ 2) 0 6 = q11EdgeS004G027082E2LogH0 := by
  have hBridge1 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt2 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge6 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge8 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G027082E2LogH0 = N3.frac (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732) (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G027082E2LogH1 = N3.frac (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927) (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125) := rfl
  have hInt19 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (15992159224187249226841 : Int) * (20839555811756390323977226267751596381596540333745330048942885030981192842549559374464646562114927 : Int) * (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) = (333269494702944955873997999650164534937402338818690863787820615450836328798920896318859795620319847438180996762535155607 : Int) * 946829257762191509288025 * 61883861173036690118481039997590511544887983094932896715759581795911816736114025513904928530078125 := rfl
  have hBridge23 : ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH1) = N3.frac (333269494702944955873997999650164534937402338818690863787820615450836328798920896318859795620319847438180996762535155607) (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 + (333269494702944955873997999650164534937402338818690863787820615450836328798920896318859795620319847438180996762535155607 : Int) * 1) * (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) = (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732 : Int) * 1 * 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH1)) = N3.frac (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732) (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732 : Int) * 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 = (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732 : Int) * 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G027082E2LogY ^ 2) * q11EdgeS004G027082E2LogH1)) = q11EdgeS004G027082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 0 5 q11EdgeS004G027082E2LogH1 q11EdgeS004G027082E2LogH0 q11EdgeS004G027082E2LogH1_exact hBridge32
theorem q11EdgeS004G027082E2LogP0_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G027082E2LogP0 := by
  have hBridge1 : q11EdgeS004G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G027082E2LogP1_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G027082E2LogP1 := by
  have hBridge1 : q11EdgeS004G027082E2LogP1 = N3.frac (15992159224187249226841) (946829257762191509288025) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (15992159224187249226841 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 1 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP0 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15992159224187249226841 : Int) * 946829257762191509288025 = (15992159224187249226841 : Int) * 946829257762191509288025 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP0 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 0 q11EdgeS004G027082E2LogP0 q11EdgeS004G027082E2LogP1 q11EdgeS004G027082E2LogP0_exact hBridge19
theorem q11EdgeS004G027082E2LogP2_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G027082E2LogP2 := by
  have hBridge1 : q11EdgeS004G027082E2LogP2 = N3.frac (255749156651757321076459395335720552274839281) (896485643354502490442714516325607499842408400625) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP1 = N3.frac (15992159224187249226841) (946829257762191509288025) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (896485643354502490442714516325607499842408400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15992159224187249226841 : Int) * (15992159224187249226841 : Int) * (896485643354502490442714516325607499842408400625 : Int) = (255749156651757321076459395335720552274839281 : Int) * 946829257762191509288025 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP1 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (255749156651757321076459395335720552274839281) (896485643354502490442714516325607499842408400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (896485643354502490442714516325607499842408400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (896485643354502490442714516325607499842408400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255749156651757321076459395335720552274839281 : Int) * 896485643354502490442714516325607499842408400625 = (255749156651757321076459395335720552274839281 : Int) * 896485643354502490442714516325607499842408400625 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP1 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 1 q11EdgeS004G027082E2LogP1 q11EdgeS004G027082E2LogP2 q11EdgeS004G027082E2LogP1_exact hBridge19
theorem q11EdgeS004G027082E2LogP3_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G027082E2LogP3 := by
  have hBridge1 : q11EdgeS004G027082E2LogP3 = N3.frac (4089981234626510629910709079035134422370789225804775123104786341321) (848818836291804326193939339117660554213597927265612706833754972715015625) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP2 = N3.frac (255749156651757321076459395335720552274839281) (896485643354502490442714516325607499842408400625) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (896485643354502490442714516325607499842408400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848818836291804326193939339117660554213597927265612706833754972715015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255749156651757321076459395335720552274839281 : Int) * (15992159224187249226841 : Int) * (848818836291804326193939339117660554213597927265612706833754972715015625 : Int) = (4089981234626510629910709079035134422370789225804775123104786341321 : Int) * 896485643354502490442714516325607499842408400625 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP2 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (4089981234626510629910709079035134422370789225804775123104786341321) (848818836291804326193939339117660554213597927265612706833754972715015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848818836291804326193939339117660554213597927265612706833754972715015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848818836291804326193939339117660554213597927265612706833754972715015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4089981234626510629910709079035134422370789225804775123104786341321 : Int) * 848818836291804326193939339117660554213597927265612706833754972715015625 = (4089981234626510629910709079035134422370789225804775123104786341321 : Int) * 848818836291804326193939339117660554213597927265612706833754972715015625 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP2 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 2 q11EdgeS004G027082E2LogP2 q11EdgeS004G027082E2LogP3 q11EdgeS004G027082E2LogP2_exact hBridge19
theorem q11EdgeS004G027082E2LogP4_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G027082E2LogP4 := by
  have hBridge1 : q11EdgeS004G027082E2LogP4 = N3.frac (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961) (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP3 = N3.frac (4089981234626510629910709079035134422370789225804775123104786341321) (848818836291804326193939339117660554213597927265612706833754972715015625) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (848818836291804326193939339117660554213597927265612706833754972715015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4089981234626510629910709079035134422370789225804775123104786341321 : Int) * (15992159224187249226841 : Int) * (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 : Int) = (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961 : Int) * 848818836291804326193939339117660554213597927265612706833754972715015625 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP3 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961) (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961 : Int) * 803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 = (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961 : Int) * 803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP3 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 3 q11EdgeS004G027082E2LogP3 q11EdgeS004G027082E2LogP4 q11EdgeS004G027082E2LogP3_exact hBridge19
theorem q11EdgeS004G027082E2LogP5_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G027082E2LogP5 := by
  have hBridge1 : q11EdgeS004G027082E2LogP5 = N3.frac (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201) (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP4 = N3.frac (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961) (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65407631128085105989038609227524718136712336948477088724960861514713084332742854380596961 : Int) * (15992159224187249226841 : Int) * (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 : Int) = (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201 : Int) * 803686508740736235304948571397279370712830949284842814490384179167685931637844487193570500390625 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP4 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201) (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201 : Int) * 760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 = (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201 : Int) * 760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP4 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 4 q11EdgeS004G027082E2LogP4 q11EdgeS004G027082E2LogP5 q11EdgeS004G027082E2LogP4_exact hBridge19
theorem q11EdgeS004G027082E2LogP6_exact : (q11EdgeS004G027082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G027082E2LogP6 := by
  have hBridge1 : q11EdgeS004G027082E2LogP6 = N3.frac (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041) (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625) := rfl
  have hBridge2 : q11EdgeS004G027082E2LogP5 = N3.frac (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201) (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625) := rfl
  have hBridge3 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hInt4 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge8 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge10 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge9.trans hBridge8
  have hInt11 : (760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1046009251477243281557856698187385954036776224092499722436777852627656943141978821090005026346152494899284230201 : Int) * (15992159224187249226841 : Int) * (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 : Int) = (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041 : Int) * 760953900544478328398286871917405859367851702412856821052599235777894784215150896368926643723362511730168701578134765625 * 946829257762191509288025 := rfl
  have hBridge15 : (q11EdgeS004G027082E2LogP5 * (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041) (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041 : Int) * 720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 = (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041 : Int) * 720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 := rfl
  have hBridge19 : (q11EdgeS004G027082E2LogP5 * (q11EdgeS004G027082E2LogY ^ 2)) = q11EdgeS004G027082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2LogY ^ 2) 5 q11EdgeS004G027082E2LogP5 q11EdgeS004G027082E2LogP6 q11EdgeS004G027082E2LogP5_exact hBridge19
def q11EdgeS004G027082E2LogPositive : QI := ⟨((-35926982885 : Rat) / 137438953472), ((-287415863065 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082E2LogPositive_exact : logPos q11EdgeS004G027082E2LogArgument q11EdgeS004G027082E2LogK = q11EdgeS004G027082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G027082E2LogArgument q11EdgeS004G027082E2LogK q11EdgeS004G027082E2LogDown q11EdgeS004G027082E2LogUp q11EdgeS004G027082E2LogY q11EdgeS004G027082E2LogH0 q11EdgeS004G027082E2LogP6 q11EdgeS004G027082E2LogPositive
    q11EdgeS004G027082E2LogDown_exact q11EdgeS004G027082E2LogUp_exact q11EdgeS004G027082E2LogY_exact q11EdgeS004G027082E2LogH0_exact q11EdgeS004G027082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2LogDown = N3.frac (423295704667) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G027082E2LogUp = N3.frac (846591409335) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G027082E2LogY = N3.frac (-126460109221) (973051518555) := rfl
  have hBridge7 : q11EdgeS004G027082E2LogH0 = N3.frac (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732) (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125) := rfl
  have hBridge8 : q11EdgeS004G027082E2LogP6 = N3.frac (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041) (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (423295704667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423295704666 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G027082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (973051518555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973051518554 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-126460109221 : Int) * 1 < (0 : Int) * 973051518555 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126460109220 rfl
  have hBridge16 : q11EdgeS004G027082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G027082E2LogY) = N3.frac (126460109221) (973051518555) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-126460109221) (973051518555))
  have hInt18 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-126460109221 : Int) * (58926719836627776242542087137290415706261983424608666084837961770348734713365539916726211362319233250661171018278912108732 : Int) * (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) = (-7451879426575215859954221326071045192210384277516103532271727097565323511111360306366831933632421440747586557435311012711308147817772 : Int) * 973051518555 * 58593450341924831286668089137640251171324581085789975221050141154897898384566619020407351566698913403222990021516376953125 := rfl
  have hBridge22 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0) = N3.frac (-7451879426575215859954221326071045192210384277516103532271727097565323511111360306366831933632421440747586557435311012711308147817772) (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7451879426575215859954221326071045192210384277516103532271727097565323511111360306366831933632421440747586557435311012711308147817772 : Int) * (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) = (-14903758853150431719908442652142090384420768555032207064543454195130647022222720612733663867264842881495173114870622025422616295635544 : Int) * 1 * 57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) = N3.frac (-14903758853150431719908442652142090384420768555032207064543454195130647022222720612733663867264842881495173114870622025422616295635544) (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701077213368713848272504767699214105911580976001688852017773175609488437209116803735106608607573645281252148534909691234046187191715622530554619178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126460109221 : Int) * (16727946499596996194865154027165358706041932033377009976226208622631590374183441148163890647827885744270322142911635692293441112025041 : Int) * (701077213368713848272504767699214105911580976001688852017773175609488437209116803735106608607573645281252148534909691234046187191715622530554619178466796875 : Int) = (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 973051518555 * 720493416843772913084557564954422749651243388682785828919314260356838601336081960660978199553798696739604564127949038504078949314122343994140625 := rfl
  have hBridge32 : ((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) = N3.frac (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061) (701077213368713848272504767699214105911580976001688852017773175609488437209116803735106608607573645281252148534909691234046187191715622530554619178466796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (973051518555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-126460109221 : Int) * (-126460109221 : Int) * (946829257762191509288025 : Int) = (15992159224187249226841 : Int) * 973051518555 * 973051518555 := rfl
  have hBridge37 : (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) = N3.frac (15992159224187249226841) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G027082E2LogY ^ 2) = (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogY) := pow_two q11EdgeS004G027082E2LogY
  have hBridge39 : (q11EdgeS004G027082E2LogY ^ 2) = N3.frac (15992159224187249226841) (946829257762191509288025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 946829257762191509288025 - (15992159224187249226841 : Int) * 1) * (946829257762191509288025 : Int) = (930837098538004260061184 : Int) * 1 * 946829257762191509288025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2)) = N3.frac (930837098538004260061184) (946829257762191509288025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (701077213368713848272504767699214105911580976001688852017773175609488437209116803735106608607573645281252148534909691234046187191715622530554619178466796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (946829257762191509288025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (689235861474771906451232354198905355435685318928631392838775448428461884123579077156483425599034005463590252883175070510974404171844552699464908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (930837098538004260061184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 946829257762191509288025 * (689235861474771906451232354198905355435685318928631392838775448428461884123579077156483425599034005463590252883175070510974404171844552699464908800000000000 : Int) = (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 701077213368713848272504767699214105911580976001688852017773175609488437209116803735106608607573645281252148534909691234046187191715622530554619178466796875 * (930837098538004260061184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))) = N3.frac (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061) (689235861474771906451232354198905355435685318928631392838775448428461884123579077156483425599034005463590252883175070510974404171844552699464908800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (689235861474771906451232354198905355435685318928631392838775448428461884123579077156483425599034005463590252883175070510974404171844552699464908800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * (344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 : Int) = (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 1 * 689235861474771906451232354198905355435685318928631392838775448428461884123579077156483425599034005463590252883175070510974404171844552699464908800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2)))) = N3.frac (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061) (344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G027082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G027082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G027082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G027082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((846591409335 : Int) * 549755813888 - (423295704667 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (846591409334 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (423295704667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (846591409334 : Int) = (1 : Int) * 1099511627776 * (423295704667 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) / q11EdgeS004G027082E2LogDown) = N3.frac (1) (846591409334) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14903758853150431719908442652142090384420768555032207064543454195130647022222720612733663867264842881495173114870622025422616295635544 : Int) * 344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 - (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375) * (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Int) = (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959 : Int) * 57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 * 344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) = N3.frac (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959) (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G027082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959 : Int) * 1 + (0 : Int) * 482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000) * (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Int) = (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959 : Int) * 482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogK : Rat) * L2.lo)) = N3.frac (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959) (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14903758853150431719908442652142090384420768555032207064543454195130647022222720612733663867264842881495173114870622025422616295635544 : Int) * 344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 + (2115417941382080771286168777642319262993705957546715299063972955820722891164170226286431254932614877629933813141460220599190511008618381347003061 : Int) * 57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375) * (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) = (-210196540118952536523536385046398816310606611417376893578701599742924988469150507508629017759278022362778161524675622673859851100182795595708851577608585647 : Int) * 57014445832586941065154558661640946811549001096327166120638661652570501499080630013369519976662136055474573471724122718040085302734375 * 344617930737385953225616177099452677717842659464315696419387724214230942061789538578241712799517002731795126441587535255487202085922276349732454400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) = N3.frac (-210196540118952536523536385046398816310606611417376893578701599742924988469150507508629017759278022362778161524675622673859851100182795595708851577608585647) (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (846591409334 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210196540118952536523536385046398816310606611417376893578701599742924988469150507508629017759278022362778161524675622673859851100182795595708851577608585647 : Int) * 846591409334 + (1 : Int) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000) * (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) = (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647 : Int) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 * 846591409334 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) / q11EdgeS004G027082E2LogDown)) = N3.frac (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647) (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G027082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647 : Int) * 1 + (0 : Int) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000) * (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Int) = (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647 : Int) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) / q11EdgeS004G027082E2LogDown)) + ((q11EdgeS004G027082E2LogK : Rat) * L2.hi)) = N3.frac (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647) (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-287415863080 : Int) * 482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 ≤ (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64952588890440769206508638817860264303159239242599489414634766200139516971459439988717769774782973350796172918017689501845889330747749336054590846130978816 rfl
  have hInt115 : (-126117924077294692149991657187440562363762460786808512828351762683134117357788328600437087289168820931478218572169188281111999277787410788249442414336759959 : Int) * 1099511627776 < ((-287415863080 : Int)+1) * 482465103032340334515862647939233748804979723250041974987142813899923318886505354009538397919323803824513177018222549357682082920291186889625436160000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 417512514141899565309354009121373484501820484007442485572508047699783801915045914020820628144540830473717004100204859855836193589543437553570845313869021183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogK : Rat) * L2.lo))) = N3.frac (-287415863080) 1099511627776 := root129_rdn_cert (-287415863080 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-287415863065 : Int)-1) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 < (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749396394031710946984616437910633566397323767253064568799296427823366816635001862807799087571967899866757546007964161593660971414024782280654529873919868927 rfl
  have hInt119 : (-210196540118002717642564654028889897097468918728891740861862062000556010074266630201388793643013302339261138270955319217585992044441616267350861177608585647 : Int) * 1099511627776 ≤ (-287415863065 : Int) * 804108505053900557526437746565389581341632872083403291645238023166538864810842256682563996532206339707521961697037582262803471533818644816042393600000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54712111022189610541821308654756014944309104830338722845941595343172048175840393874764908960238439840764415689073420669142500119793862535387863726080131072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) / q11EdgeS004G027082E2LogDown)) + ((q11EdgeS004G027082E2LogK : Rat) * L2.hi))) = N3.frac (-287415863065) 1099511627776 := root129_rup_cert (-287415863065 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G027082E2LogPositive.lo = N3.frac (-35926982885) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G027082E2LogPositive.hi = N3.frac (-287415863065) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-287415863080 : Int) * 137438953472 = (-35926982885 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogK : Rat) * L2.lo))) = q11EdgeS004G027082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-287415863065 : Int) * 1099511627776 = (-287415863065 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G027082E2LogY * q11EdgeS004G027082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G027082E2LogY) * q11EdgeS004G027082E2LogP6) / ((1 : Rat) - (q11EdgeS004G027082E2LogY ^ 2))))) + ((q11EdgeS004G027082E2LogUp - q11EdgeS004G027082E2LogDown) / q11EdgeS004G027082E2LogDown)) + ((q11EdgeS004G027082E2LogK : Rat) * L2.hi))) = q11EdgeS004G027082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G027082E2LogValue : QI := ⟨((-35926982885 : Rat) / 137438953472), ((-287415863065 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G027082E2LogValue_exact : logI q11EdgeS004G027082E2LogArgument = q11EdgeS004G027082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G027082E2LogArgument q11EdgeS004G027082E2LogK q11EdgeS004G027082E2LogPositive q11EdgeS004G027082E2LogValue q11EdgeS004G027082E2LogK_exact q11EdgeS004G027082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2LogArgument = N3.frac (28494393100407726643903522150705570116605201) (37007127871676469940066328070505530025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37007127871676469940066328070505530025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37007127871676469940066328070505530024999999 rfl
  have hInt7 : (0 : Int) * 37007127871676469940066328070505530025000000 < (28494393100407726643903522150705570116605201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28494393100407726643903522150705570116605200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G027082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082E2LogPositive.lo = N3.frac (-35926982885) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G027082E2LogPositive.hi = N3.frac (-287415863065) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G027082E2LogValue.lo = N3.frac (-35926982885) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G027082E2LogValue.hi = N3.frac (-287415863065) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-35926982885 : Int) * 137438953472 = (-35926982885 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G027082E2LogPositive.lo = q11EdgeS004G027082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-287415863065 : Int) * 1099511627776 = (-287415863065 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G027082E2LogPositive.hi = q11EdgeS004G027082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G027082E2AtanMagnitude : Rat := ((297415750161737077399 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082E2AtanReduced : Rat := ((297415750161737077399 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082E2AtanRatio : Rat := ((297415750161737077399 : Rat) / 5329722035150000000000)
def q11EdgeS004G027082E2AtanDown : Rat := ((61356309659 : Rat) / 1099511627776)
def q11EdgeS004G027082E2AtanUp : Rat := ((15339077415 : Rat) / 274877906944)
def q11EdgeS004G027082E2AtanIndex : Nat := 0
theorem q11EdgeS004G027082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G027082E2AtanArgument = q11EdgeS004G027082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G027082E2AtanArgument = N3.frac (-297415750161737077399) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-297415750161737077399 : Int) * 1 < (0 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297415750161737077398 rfl
  have hBridge6 : q11EdgeS004G027082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G027082E2AtanArgument) = N3.frac (297415750161737077399) (5329722035150000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-297415750161737077399) (5329722035150000000000))
  have hBridge8 : q11EdgeS004G027082E2AtanMagnitude = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (297415750161737077399 : Int) * 5329722035150000000000 = (297415750161737077399 : Int) * 5329722035150000000000 := rfl
  have hBridge12 : (-q11EdgeS004G027082E2AtanArgument) = q11EdgeS004G027082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G027082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G027082E2AtanMagnitude = q11EdgeS004G027082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G027082E2AtanMagnitude = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (297415750161737077399 : Int) * 1 ≤ (1 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5032306284988262922601 rfl
  have hBridge6 : q11EdgeS004G027082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G027082E2AtanReduced = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt8 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (297415750161737077399 : Int) * 5329722035150000000000 = (297415750161737077399 : Int) * 5329722035150000000000 := rfl
  have hBridge11 : q11EdgeS004G027082E2AtanMagnitude = q11EdgeS004G027082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G027082E2AtanIndex_exact : atIdx q11EdgeS004G027082E2AtanReduced = q11EdgeS004G027082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G027082E2AtanReduced = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (297415750161737077399 : Int) * 8 < (1 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950396033856103380807 rfl
  have hBridge13 : q11EdgeS004G027082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G027082E2AtanIndex]
theorem q11EdgeS004G027082E2AtanRatio_exact : (q11EdgeS004G027082E2AtanReduced - (q11EdgeS004G027082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G027082E2AtanReduced * ((q11EdgeS004G027082E2AtanIndex : Rat) / 4)) = q11EdgeS004G027082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G027082E2AtanReduced = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G027082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G027082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G027082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((297415750161737077399 : Int) * 1 - (0 : Int) * 5329722035150000000000) * (5329722035150000000000 : Int) = (297415750161737077399 : Int) * 5329722035150000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G027082E2AtanReduced - ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (297415750161737077399) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297415750161737077399 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5329722035150000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G027082E2AtanReduced * ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G027082E2AtanReduced * ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (297415750161737077399 : Int) * 1 * (5329722035150000000000 : Int) = (297415750161737077399 : Int) * 5329722035150000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082E2AtanReduced - ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082E2AtanReduced * ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (297415750161737077399) (5329722035150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G027082E2AtanRatio = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt35 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5329722035150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (297415750161737077399 : Int) * 5329722035150000000000 = (297415750161737077399 : Int) * 5329722035150000000000 := rfl
  have hBridge38 : ((q11EdgeS004G027082E2AtanReduced - ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G027082E2AtanReduced * ((q11EdgeS004G027082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G027082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G027082E2AtanDown_exact : rdn q11EdgeS004G027082E2AtanRatio = q11EdgeS004G027082E2AtanDown := by
  have hBridge1 : q11EdgeS004G027082E2AtanRatio = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt2 : 0 < (5329722035150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61356309659 : Int) * 5329722035150000000000 ≤ (297415750161737077399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1492586728857390234624 rfl
  have hInt4 : (297415750161737077399 : Int) * 1099511627776 < ((61356309659 : Int)+1) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3837135306292609765375 rfl
  have hBridge5 : (rdn q11EdgeS004G027082E2AtanRatio) = N3.frac (61356309659) 1099511627776 := root129_rdn_cert (61356309659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61356309659 : Int) * 1099511627776 = (61356309659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G027082E2AtanRatio) = q11EdgeS004G027082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G027082E2AtanUp_exact : rup q11EdgeS004G027082E2AtanRatio = q11EdgeS004G027082E2AtanUp := by
  have hBridge1 : q11EdgeS004G027082E2AtanRatio = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt2 : 0 < (5329722035150000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61356309660 : Int)-1) * 5329722035150000000000 < (297415750161737077399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1492586728857390234623 rfl
  have hInt4 : (297415750161737077399 : Int) * 1099511627776 ≤ (61356309660 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3837135306292609765376 rfl
  have hBridge5 : (rup q11EdgeS004G027082E2AtanRatio) = N3.frac (61356309660) 1099511627776 := root129_rup_cert (61356309660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G027082E2AtanUp = N3.frac (15339077415) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61356309660 : Int) * 274877906944 = (15339077415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G027082E2AtanRatio) = q11EdgeS004G027082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G027082E2AtanH0 : Rat := ((8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G027082E2AtanH1 : Rat := ((2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G027082E2AtanH2 : Rat := ((1221708123013800188572687480461684303361828835387758234906767869883639912493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G027082E2AtanH3 : Rat := ((144339118842752288339851204759495867486569659583055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G027082E2AtanH4 : Rat := ((13264302645146181051501407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G027082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G027082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G027082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G027082E2AtanP1 : Rat := ((3764596734971096696281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G027082E2AtanP2 : Rat := ((14172188576955041659378313886035872759230961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G027082E2AtanP3 : Rat := ((53352574844199623001881908611886499531306106908223043973348756041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G027082E2AtanP4 : Rat := ((200850929060774968766202951206787607012953243162748324437102299309703734497636140983521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G027082E2AtanP5 : Rat := ((756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G027082E2AtanP6 : Rat := ((2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G027082E2AtanH6_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 6 0 = q11EdgeS004G027082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G027082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G027082E2AtanH5_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 5 1 = q11EdgeS004G027082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3764596734971096696281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH6)) = q11EdgeS004G027082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 5 0 q11EdgeS004G027082E2AtanH6 q11EdgeS004G027082E2AtanH5 q11EdgeS004G027082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a9f80ae63bc0acc7 : q11EdgeS004G027082E2AtanH4 = N3.frac (13264302645146181051501407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanH4_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 4 2 = q11EdgeS004G027082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH4 = N3.frac (13264302645146181051501407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9f80ae63bc0acc7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3764596734971096696281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3764596734971096696281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH5) = N3.frac (-3764596734971096696281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3764596734971096696281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264302645146181051501407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH5)) = N3.frac (13264302645146181051501407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264302645146181051501407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264302645146181051501407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH5)) = q11EdgeS004G027082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 4 1 q11EdgeS004G027082E2AtanH5 q11EdgeS004G027082E2AtanH4 q11EdgeS004G027082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_810034c917166e67 : q11EdgeS004G027082E2AtanH3 = N3.frac (144339118842752288339851204759495867486569659583055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanH3_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 3 3 = q11EdgeS004G027082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH3 = N3.frac (144339118842752288339851204759495867486569659583055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_810034c917166e67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH4 = N3.frac (13264302645146181051501407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a9f80ae63bc0acc7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3764596734971096696281 : Int) * (13264302645146181051501407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49934750429585794616227668488021637052523167367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH4) = N3.frac (-49934750429585794616227668488021637052523167367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49934750429585794616227668488021637052523167367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144339118842752288339851204759495867486569659583055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH4)) = N3.frac (144339118842752288339851204759495867486569659583055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144339118842752288339851204759495867486569659583055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144339118842752288339851204759495867486569659583055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH4)) = q11EdgeS004G027082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 3 2 q11EdgeS004G027082E2AtanH4 q11EdgeS004G027082E2AtanH3 q11EdgeS004G027082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5a0b5ff08807e742 : q11EdgeS004G027082E2AtanH2 = N3.frac (1221708123013800188572687480461684303361828835387758234906767869883639912493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanH2_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 2 4 = q11EdgeS004G027082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH2 = N3.frac (1221708123013800188572687480461684303361828835387758234906767869883639912493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a0b5ff08807e742
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH3 = N3.frac (144339118842752288339851204759495867486569659583055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_810034c917166e67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3764596734971096696281 : Int) * (144339118842752288339851204759495867486569659583055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-543378575524030365707537510631645621323501029409140614301045522429118455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH3) = N3.frac (-543378575524030365707537510631645621323501029409140614301045522429118455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-543378575524030365707537510631645621323501029409140614301045522429118455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221708123013800188572687480461684303361828835387758234906767869883639912493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH3)) = N3.frac (1221708123013800188572687480461684303361828835387758234906767869883639912493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221708123013800188572687480461684303361828835387758234906767869883639912493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221708123013800188572687480461684303361828835387758234906767869883639912493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH3)) = q11EdgeS004G027082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 2 3 q11EdgeS004G027082E2AtanH3 q11EdgeS004G027082E2AtanH2 q11EdgeS004G027082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f8a5e2d48978ebd : q11EdgeS004G027082E2AtanH1 = N3.frac (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanH1_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 1 5 = q11EdgeS004G027082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH1 = N3.frac (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f8a5e2d48978ebd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH2 = N3.frac (1221708123013800188572687480461684303361828835387758234906767869883639912493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a0b5ff08807e742
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3764596734971096696281 : Int) * (1221708123013800188572687480461684303361828835387758234906767869883639912493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4599238410985419148907686318642737161680837417567245238518876920968801985094955992774984238538533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH2) = N3.frac (-4599238410985419148907686318642737161680837417567245238518876920968801985094955992774984238538533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4599238410985419148907686318642737161680837417567245238518876920968801985094955992774984238538533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH2)) = N3.frac (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH2)) = q11EdgeS004G027082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 1 4 q11EdgeS004G027082E2AtanH2 q11EdgeS004G027082E2AtanH1 q11EdgeS004G027082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a2b753c617d61a05 : q11EdgeS004G027082E2AtanH0 = N3.frac (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanH0_exact : hsum (-q11EdgeS004G027082E2AtanDown ^ 2) 0 6 = q11EdgeS004G027082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge8 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (-3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G027082E2AtanH0 = N3.frac (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b753c617d61a05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G027082E2AtanH1 = N3.frac (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f8a5e2d48978ebd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3764596734971096696281 : Int) * (2462465788077665726017342384307189955204442885904366704050314180113694981291544879283746226173206747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9270190665775208922015836231700326655192599615098856398841041263344700837150837339661964637087568355880966783291279007907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH1) = N3.frac (-9270190665775208922015836231700326655192599615098856398841041263344700837150837339661964637087568355880966783291279007907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9270190665775208922015836231700326655192599615098856398841041263344700837150837339661964637087568355880966783291279007907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH1)) = N3.frac (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G027082E2AtanDown ^ 2)) * q11EdgeS004G027082E2AtanH1)) = q11EdgeS004G027082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G027082E2AtanDown ^ 2) 0 5 q11EdgeS004G027082E2AtanH1 q11EdgeS004G027082E2AtanH0 q11EdgeS004G027082E2AtanH1_exact hBridge33
theorem q11EdgeS004G027082E2AtanP0_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G027082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G027082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d49f313e630f5a11 : q11EdgeS004G027082E2AtanP1 = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP1_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G027082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP1 = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d49f313e630f5a11
  have hBridge2 : q11EdgeS004G027082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP0 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3764596734971096696281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3764596734971096696281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP0 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 0 q11EdgeS004G027082E2AtanP0 q11EdgeS004G027082E2AtanP1 q11EdgeS004G027082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0cdc3561aab4e721 : q11EdgeS004G027082E2AtanP2 = N3.frac (14172188576955041659378313886035872759230961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP2_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G027082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP2 = N3.frac (14172188576955041659378313886035872759230961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cdc3561aab4e721
  have hBridge2 : q11EdgeS004G027082E2AtanP1 = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d49f313e630f5a11
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3764596734971096696281 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14172188576955041659378313886035872759230961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP1 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (14172188576955041659378313886035872759230961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14172188576955041659378313886035872759230961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14172188576955041659378313886035872759230961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP1 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 1 q11EdgeS004G027082E2AtanP1 q11EdgeS004G027082E2AtanP2 q11EdgeS004G027082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f41293ae453df5ed : q11EdgeS004G027082E2AtanP3 = N3.frac (53352574844199623001881908611886499531306106908223043973348756041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP3_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G027082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP3 = N3.frac (53352574844199623001881908611886499531306106908223043973348756041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f41293ae453df5ed
  have hBridge2 : q11EdgeS004G027082E2AtanP2 = N3.frac (14172188576955041659378313886035872759230961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0cdc3561aab4e721
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14172188576955041659378313886035872759230961 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53352574844199623001881908611886499531306106908223043973348756041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP2 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (53352574844199623001881908611886499531306106908223043973348756041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53352574844199623001881908611886499531306106908223043973348756041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53352574844199623001881908611886499531306106908223043973348756041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP2 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 2 q11EdgeS004G027082E2AtanP2 q11EdgeS004G027082E2AtanP3 q11EdgeS004G027082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b008ea09665b3cda : q11EdgeS004G027082E2AtanP4 = N3.frac (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP4_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G027082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP4 = N3.frac (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b008ea09665b3cda
  have hBridge2 : q11EdgeS004G027082E2AtanP3 = N3.frac (53352574844199623001881908611886499531306106908223043973348756041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f41293ae453df5ed
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53352574844199623001881908611886499531306106908223043973348756041 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP3 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP3 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 3 q11EdgeS004G027082E2AtanP3 q11EdgeS004G027082E2AtanP4 q11EdgeS004G027082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_af64b68d2f76fe65 : q11EdgeS004G027082E2AtanP5 = N3.frac (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP5_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G027082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP5 = N3.frac (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af64b68d2f76fe65
  have hBridge2 : q11EdgeS004G027082E2AtanP4 = N3.frac (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b008ea09665b3cda
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200850929060774968766202951206787607012953243162748324437102299309703734497636140983521 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP4 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP4 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 4 q11EdgeS004G027082E2AtanP4 q11EdgeS004G027082E2AtanP5 q11EdgeS004G027082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_31d58da56b06e9b1 : q11EdgeS004G027082E2AtanP6 = N3.frac (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanP6_exact : (q11EdgeS004G027082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G027082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G027082E2AtanP6 = N3.frac (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31d58da56b06e9b1
  have hBridge2 : q11EdgeS004G027082E2AtanP5 = N3.frac (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_af64b68d2f76fe65
  have hBridge3 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61356309659 : Int) * (61356309659 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3764596734971096696281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G027082E2AtanDown ^ 2) = (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanDown) := pow_two q11EdgeS004G027082E2AtanDown
  have hBridge10 : (q11EdgeS004G027082E2AtanDown ^ 2) = N3.frac (3764596734971096696281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (756122751758104808582087706128674632598302962138322813848357053874339515237886270482469130133537189162985401 : Int) * (3764596734971096696281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G027082E2AtanP5 * (q11EdgeS004G027082E2AtanDown ^ 2)) = N3.frac (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G027082E2AtanP5 * (q11EdgeS004G027082E2AtanDown ^ 2)) = q11EdgeS004G027082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G027082E2AtanDown ^ 2) 5 q11EdgeS004G027082E2AtanP5 q11EdgeS004G027082E2AtanP6 q11EdgeS004G027082E2AtanP5_exact hBridge19
def q11EdgeS004G027082E2AtanSeries : QI := ⟨((8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Rat) / (45045 * 2 ^ 520)), ((8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082E2AtanShifted : QI := ⟨((8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Rat) / (45045 * 2 ^ 520)), ((8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082E2AtanPositive : QI := ⟨((8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Rat) / (45045 * 2 ^ 520)), ((8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G027082E2AtanValue : QI := ⟨((-1915398141 : Rat) / 34359738368), ((-30646370255 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_949103b14e932811 : q11EdgeS004G027082E2AtanSeries.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_68742f8af77f40f8 : q11EdgeS004G027082E2AtanSeries.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanSeries_exact : atser q11EdgeS004G027082E2AtanRatio = q11EdgeS004G027082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G027082E2AtanRatio q11EdgeS004G027082E2AtanDown q11EdgeS004G027082E2AtanUp q11EdgeS004G027082E2AtanH0 q11EdgeS004G027082E2AtanP6 q11EdgeS004G027082E2AtanSeries
    q11EdgeS004G027082E2AtanDown_exact q11EdgeS004G027082E2AtanUp_exact q11EdgeS004G027082E2AtanH0_exact q11EdgeS004G027082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2AtanDown = N3.frac (61356309659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G027082E2AtanUp = N3.frac (15339077415) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G027082E2AtanH0 = N3.frac (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a2b753c617d61a05
  have hBridge7 : q11EdgeS004G027082E2AtanP6 = N3.frac (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31d58da56b06e9b1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61356309659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61356309659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G027082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61356309659 : Int) * (8938225636905363054235744094758735817897237972538160615559393629149999309451203902052059184478590017569523524102278785539933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (548416539979977954033506326264297633738277567283864720922540209016399166590324231964655248861463375573701935905904367153134580658112847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) = N3.frac (548416539979977954033506326264297633738277567283864720922540209016399166590324231964655248861463375573701935905904367153134580658112847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61356309659 : Int) * (2846497242505922426633016813473365573043562797205839194750876448151631876208743321490186306627669226390760863051106412562133993681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) = N3.frac (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat)) = N3.frac (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((548416539979977954033506326264297633738277567283864720922540209016399166590324231964655248861463375573701935905904367153134580658112847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) - ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat))) = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((548416539979977954033506326264297633738277567283864720922540209016399166590324231964655248861463375573701935905904367153134580658112847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (174650566254682993549928088360825261448570822081973689596093982714441583582838810156600060359048797071856498449981776591722900894141785264779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8618933896111681266749360452961709958690492895092663190389497416665348737732800029539338850068112116967112624295600575997765362154107009113543742557170328419171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) + ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat))) = N3.frac (8618933896111681266749360452961709958690492895092663190389497416665348737732800029539338850068112116967112624295600575997765362154107009113543742557170328419171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15339077415 : Int) * 1099511627776 - (61356309659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G027082E2AtanUp - q11EdgeS004G027082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8618933896111681266749360452961709958690492895092663190389497416665348737732800029539338850068112116967112624295600575997765362154107009113543742557170328419171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) + ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G027082E2AtanUp - q11EdgeS004G027082E2AtanDown)) = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G027082E2AtanSeries.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949103b14e932811
  have hBridge52 : q11EdgeS004G027082E2AtanSeries.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68742f8af77f40f8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) - ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat))) = q11EdgeS004G027082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanH0) + ((q11EdgeS004G027082E2AtanDown * q11EdgeS004G027082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G027082E2AtanUp - q11EdgeS004G027082E2AtanDown)) = q11EdgeS004G027082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_289064b13b1d1e34 : q11EdgeS004G027082E2AtanShifted.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b692424294d18502 : q11EdgeS004G027082E2AtanShifted.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanShifted_exact : atanS q11EdgeS004G027082E2AtanReduced = q11EdgeS004G027082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G027082E2AtanReduced q11EdgeS004G027082E2AtanRatio q11EdgeS004G027082E2AtanIndex q11EdgeS004G027082E2AtanSeries q11EdgeS004G027082E2AtanShifted
    q11EdgeS004G027082E2AtanIndex_exact q11EdgeS004G027082E2AtanRatio_exact q11EdgeS004G027082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2AtanSeries.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_949103b14e932811
  have hBridge5 : q11EdgeS004G027082E2AtanSeries.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_68742f8af77f40f8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G027082E2AtanSeries.lo) = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G027082E2AtanSeries.hi) = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G027082E2AtanShifted.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_289064b13b1d1e34
  have hBridge17 : q11EdgeS004G027082E2AtanShifted.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b692424294d18502
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G027082E2AtanSeries.lo) = q11EdgeS004G027082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G027082E2AtanSeries.hi) = q11EdgeS004G027082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G027082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8ccd651a38740826 : q11EdgeS004G027082E2AtanPositive.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0962b8dd7298aa1 : q11EdgeS004G027082E2AtanPositive.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G027082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G027082E2AtanPositive_exact : atanP q11EdgeS004G027082E2AtanMagnitude = q11EdgeS004G027082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G027082E2AtanMagnitude q11EdgeS004G027082E2AtanReduced q11EdgeS004G027082E2AtanShifted q11EdgeS004G027082E2AtanPositive
    q11EdgeS004G027082E2AtanReduced_exact q11EdgeS004G027082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2AtanMagnitude = N3.frac (297415750161737077399) (5329722035150000000000) := rfl
  have hInt5 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (297415750161737077399 : Int) * 1 ≤ (1 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5032306284988262922601 rfl
  have hBridge8 : q11EdgeS004G027082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082E2AtanShifted.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_289064b13b1d1e34
  have hBridge10 : q11EdgeS004G027082E2AtanShifted.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b692424294d18502
  have hBridge11 : q11EdgeS004G027082E2AtanPositive.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccd651a38740826
  have hBridge12 : q11EdgeS004G027082E2AtanPositive.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0962b8dd7298aa1
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G027082E2AtanShifted.lo = q11EdgeS004G027082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G027082E2AtanShifted.hi = q11EdgeS004G027082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G027082E2AtanValue_exact : atanI q11EdgeS004G027082E2AtanArgument = q11EdgeS004G027082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G027082E2AtanArgument q11EdgeS004G027082E2AtanMagnitude q11EdgeS004G027082E2AtanPositive q11EdgeS004G027082E2AtanValue
    q11EdgeS004G027082E2AtanMagnitude_exact q11EdgeS004G027082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2AtanArgument = N3.frac (-297415750161737077399) (5329722035150000000000) := rfl
  have hInt5 : 0 < (5329722035150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5329722035149999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-297415750161737077399 : Int) * 1 < (0 : Int) * 5329722035150000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297415750161737077398 rfl
  have hBridge8 : q11EdgeS004G027082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G027082E2AtanPositive.lo = N3.frac (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ccd651a38740826
  have hBridge10 : q11EdgeS004G027082E2AtanPositive.hi = N3.frac (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0962b8dd7298aa1
  have hBridge11 : (-q11EdgeS004G027082E2AtanPositive.hi) = N3.frac (-8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-61292740512 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44841237163498135380637575981747776753632741486635724021170044827901973517265757702456791273030786329709299077538205976460820421636177658043615647963776941031424 rfl
  have hInt14 : (-8618933896252300430198344323024294005906526071335108793725841042155799462979124899514475192426431305379607620136494980110129123482432463178017283368792169397091 : Int) * 1099511627776 < ((-61292740512 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 109771168136793521925042284765562901982318115060841872061916758431604422830807950731473558233766823884766857095776421648680259553087440452225082904222861933674495 rfl
  have hBridge15 : (rdn (-q11EdgeS004G027082E2AtanPositive.hi)) = N3.frac (-61292740512) 1099511627776 := root129_rdn_cert (-61292740512 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G027082E2AtanPositive.lo) = N3.frac (-8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-61292740510 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44842567933673910559011341137120024943386664397503896474950954246448750950160515552146770843921464249034883954610675706433618879863681708145656227523271688454143 rfl
  have hInt19 : (-8618933896111680056420936308008564657688840554573601351793700388587679836801499818459164620995157731728694336087436868032231103780395228473840546154598443500701 : Int) * 1099511627776 ≤ (-61292740510 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 109769837366617746746668519610190653792564192149973699608135849013057645397913192881783578662876145965441272218703951918707461094859936402123042324663367186251776 rfl
  have hBridge20 : (rup (-q11EdgeS004G027082E2AtanPositive.lo)) = N3.frac (-61292740510) 1099511627776 := root129_rup_cert (-61292740510 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G027082E2AtanValue.lo = N3.frac (-1915398141) (34359738368) := rfl
  have hBridge22 : q11EdgeS004G027082E2AtanValue.hi = N3.frac (-30646370255) (549755813888) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-61292740512 : Int) * 34359738368 = (-1915398141 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G027082E2AtanPositive.hi)) = q11EdgeS004G027082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-61292740510 : Int) * 549755813888 = (-30646370255 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G027082E2AtanPositive.lo)) = q11EdgeS004G027082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G027082E2 : EV := ⟨⟨((7081594747 : Rat) / 1099511627776), ((3540797375 : Rat) / 549755813888)⟩, ⟨((-35926982885 : Rat) / 274877906944), ((-287415863065 : Rat) / 2199023255552)⟩, ⟨((-1915398141 : Rat) / 34359738368), ((-30646370255 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G027082E2AtU_exact : edge q11EdgeS004G027082E2U q11EdgeS004G027082Y = q11EdgeS004G027082E2 := by
  refine q11Edge082_exact q11EdgeS004G027082E2U q11EdgeS004G027082Y q11EdgeS004G027082E2LogArgument q11EdgeS004G027082E2AtanArgument q11EdgeS004G027082E2LogValue q11EdgeS004G027082E2AtanValue q11EdgeS004G027082E2
    q11EdgeS004G027082E2LogArgument_exact q11EdgeS004G027082E2AtanArgument_exact q11EdgeS004G027082E2LogValue_exact q11EdgeS004G027082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G027082E2U = N3.frac (-297415750161737077399) (6083348409525503245000) := rfl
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
  have hInt16 : 0 < (6083348409525503245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6083348409525503244999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-297415750161737077399 : Int) * 1 < (0 : Int) * 6083348409525503245000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297415750161737077398 rfl
  have hBridge19 : q11EdgeS004G027082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1216669681905100649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216669681905100648 rfl
  have hInt22 : (0 : Int) * 1216669681905100649 ≤ (1065944407030000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1065944407030000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G027082E2LogValue.lo = N3.frac (-35926982885) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G027082E2LogValue.hi = N3.frac (-287415863065) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-35926982885 : Int) * (274877906944 : Int) = (-35926982885 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) = N3.frac (-35926982885) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-287415863065 : Int) * (2199023255552 : Int) = (-287415863065 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) = N3.frac (-287415863065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G027082E2AtanValue.lo = N3.frac (-1915398141) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G027082E2AtanValue.hi = N3.frac (-30646370255) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-287415863065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2486439118617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2486439118617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-297415750161737077399 : Int) * (-2486439118617 : Int) * (13377424624171853473391040266240000 : Int) = (739506155694963413925659070837183 : Int) * 6083348409525503245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) - (1 : Rat))) = N3.frac (739506155694963413925659070837183) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (326597280863570641440210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1065944407030000000 : Int) * (-1915398141 : Int) * (326597280863570641440210944 : Int) = (-15950843247145385400234375 : Int) * 1216669681905100649 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.lo) = N3.frac (-15950843247145385400234375) (326597280863570641440210944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (326597280863570641440210944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13377424624171853473391040266240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((739506155694963413925659070837183 : Int) * 326597280863570641440210944 + (-15950843247145385400234375 : Int) * 13377424624171853473391040266240000) * (13377424624171853473391040266240000 : Int) = (86159616291888427932059070837183 : Int) * 13377424624171853473391040266240000 * 326597280863570641440210944 := rfl
  have hBridge57 : ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.lo)) = N3.frac (86159616291888427932059070837183) (13377424624171853473391040266240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-35926982885 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-310804889829 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) - (1 : Rat)) = N3.frac (-310804889829) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6083348409525503245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-297415750161737077399 : Int) * (-310804889829 : Int) * (1672178078021481684173880033280000 : Int) = (92438269462428081272260640874771 : Int) * 6083348409525503245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) - (1 : Rat))) = N3.frac (92438269462428081272260640874771) (1672178078021481684173880033280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1216669681905100649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1065944407030000000 : Int) * (-30646370255 : Int) * (5225556493817130263043375104 : Int) = (-255213491945998475723828125 : Int) * 1216669681905100649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.hi) = N3.frac (-255213491945998475723828125) (5225556493817130263043375104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5225556493817130263043375104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1672178078021481684173880033280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((92438269462428081272260640874771 : Int) * 5225556493817130263043375104 + (-255213491945998475723828125 : Int) * 1672178078021481684173880033280000) * (1672178078021481684173880033280000 : Int) = (10769952039708569040635640874771 : Int) * 1672178078021481684173880033280000 * 5225556493817130263043375104 := rfl
  have hBridge77 : ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.hi)) = N3.frac (10769952039708569040635640874771) (1672178078021481684173880033280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13377424624171853473391040266240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7081594747 : Int) * 13377424624171853473391040266240000 ≤ (86159616291888427932059070837183 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10725967758136239485306505955115008 rfl
  have hInt80 : (86159616291888427932059070837183 : Int) * 1099511627776 < ((7081594747 : Int)+1) * 13377424624171853473391040266240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2651456866035613988084534311124991 rfl
  have hBridge81 : (rdn ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.lo))) = N3.frac (7081594747) 1099511627776 := root129_rdn_cert (7081594747 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1672178078021481684173880033280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7081594750 : Int)-1) * 1672178078021481684173880033280000 < (10769952039708569040635640874771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1539583130679546941308829534519295 rfl
  have hInt84 : (10769952039708569040635640874771 : Int) * 1099511627776 ≤ (7081594750 : Int) * 1672178078021481684173880033280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132594947341934742865050498760704 rfl
  have hBridge85 : (rup ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.hi))) = N3.frac (7081594750) 1099511627776 := root129_rup_cert (7081594750 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G027082E2.g.lo = N3.frac (7081594747) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7081594747 : Int) * 1099511627776 = (7081594747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.lo))) = q11EdgeS004G027082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G027082E2.g.hi = N3.frac (3540797375) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7081594750 : Int) * 549755813888 = (3540797375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G027082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G027082Y * q11EdgeS004G027082E2AtanValue.hi))) = q11EdgeS004G027082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G027082E2.l.lo = N3.frac (-35926982885) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-35926982885 : Int) * 274877906944 = (-35926982885 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.lo) = q11EdgeS004G027082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G027082E2.l.hi = N3.frac (-287415863065) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-287415863065 : Int) * 2199023255552 = (-287415863065 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G027082E2LogValue.hi) = q11EdgeS004G027082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G027082E2.a.lo = N3.frac (-1915398141) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-1915398141 : Int) * 34359738368 = (-1915398141 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G027082E2AtanValue.lo = q11EdgeS004G027082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G027082E2.a.hi = N3.frac (-30646370255) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-30646370255 : Int) * 549755813888 = (-30646370255 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G027082E2AtanValue.hi = q11EdgeS004G027082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G027082E2_exact : edge (q11EdgeS004G027082X - 2) q11EdgeS004G027082Y = q11EdgeS004G027082E2 := by
  rw [q11EdgeS004G027082E2U_exact]
  exact q11EdgeS004G027082E2AtU_exact

end Li2Lean.P0.Q11Data
end
