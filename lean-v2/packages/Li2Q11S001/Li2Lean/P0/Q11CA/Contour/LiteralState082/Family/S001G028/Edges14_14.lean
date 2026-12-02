/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082E0U : Rat := ((12029923171461034079081 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082E0LogArgument : Rat := ((145081604658431908133649388993776065761804561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082E0AtanArgument : Rat := ((12029923171461034079081 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082E0U_exact : q11EdgeS001G028082X = q11EdgeS001G028082E0U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082E0U = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029923171461034079081 : Int) * 5013827087476470845000 = (12029923171461034079081 : Int) * 5013827087476470845000 := rfl
  have hBridge6 : q11EdgeS001G028082X = q11EdgeS001G028082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G028082E0LogArgument_exact : q11EdgeS001G028082E0U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082E0LogArgument := by
  have hBridge1 : q11EdgeS001G028082E0U = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029923171461034079081 : Int) * (12029923171461034079081 : Int) * (25138462063112790426880581496135014025000000 : Int) = (144719051511255104342326888993776065761804561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082E0U * q11EdgeS001G028082E0U) = N3.frac (144719051511255104342326888993776065761804561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0U ^ 2) = (q11EdgeS001G028082E0U * q11EdgeS001G028082E0U) := pow_two q11EdgeS001G028082E0U
  have hBridge8 : (q11EdgeS001G028082E0U ^ 2) = N3.frac (144719051511255104342326888993776065761804561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144719051511255104342326888993776065761804561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082E0U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082E0LogArgument = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 = (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082E0U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082E0AtanArgument_exact : q11EdgeS001G028082E0U / q11EdgeS001G028082Y = q11EdgeS001G028082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G028082E0U = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12029923171461034079081 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (12029923171461034079081 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082E0U / q11EdgeS001G028082Y) = N3.frac (12029923171461034079081) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082E0AtanArgument = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12029923171461034079081 : Int) * 602123863650000000000 = (12029923171461034079081 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082E0U / q11EdgeS001G028082Y) = q11EdgeS001G028082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082E0LogK : Int := 3
def q11EdgeS001G028082E0LogDown : Rat := ((793201424265 : Rat) / 1099511627776)
def q11EdgeS001G028082E0LogUp : Rat := ((396600712133 : Rat) / 549755813888)
def q11EdgeS001G028082E0LogY : Rat := ((-306310203511 : Rat) / 1892713052041)
theorem q11EdgeS001G028082E0LogK_exact : logRed q11EdgeS001G028082E0LogArgument = q11EdgeS001G028082E0LogK := by
  have hBridge1 : q11EdgeS001G028082E0LogArgument = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6319700508095262851268323244021280464466959 : Int) * 145081604658431908133649388993776065761804561 + (36472887178748743613127566871809771703422992 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082E0LogArgument.num = (145081604658431908133649388993776065761804561 : Int) ∧ q11EdgeS001G028082E0LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (-6319700508095262851268323244021280464466959) (36472887178748743613127566871809771703422992) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145081604658431908133649388993776065761804561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145081604658431908133649388993776065761804561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145081604658431908133649388993776065761804561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100553848252451161707522325984540056100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145081604658431908133649388993776065761804561 : Int) * 1 * (100553848252451161707522325984540056100000000 : Int) = (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082E0LogArgument / pow2z (2 : Int)) = N3.frac (145081604658431908133649388993776065761804561) (100553848252451161707522325984540056100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100553848252451161707522325984540056100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100553848252451161707522325984540056099999999 rfl
  have hInt41 : (4 : Int) * 100553848252451161707522325984540056100000000 < (145081604658431908133649388993776065761804561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33029420965491077570858863043167972885413682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G028082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145081604658431908133649388993776065761804561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G028082E0LogDown_exact : rdn (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK) = q11EdgeS001G028082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogArgument = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201107696504902323415044651969080112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145081604658431908133649388993776065761804561 : Int) * 1 * (201107696504902323415044651969080112200000000 : Int) = (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK) = N3.frac (145081604658431908133649388993776065761804561) (201107696504902323415044651969080112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201107696504902323415044651969080112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793201424265 : Int) * 201107696504902323415044651969080112200000000 ≤ (145081604658431908133649388993776065761804561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4686308165457181368959059664951819291086336 rfl
  have hInt18 : (145081604658431908133649388993776065761804561 : Int) * 1099511627776 < ((793201424265 : Int)+1) * 201107696504902323415044651969080112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196421388339445142046085592304128292908913663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK)) = N3.frac (793201424265) 1099511627776 := root129_rdn_cert (793201424265 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082E0LogDown = N3.frac (793201424265) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793201424265 : Int) * 1099511627776 = (793201424265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK)) = q11EdgeS001G028082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082E0LogUp_exact : rup (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK) = q11EdgeS001G028082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G028082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G028082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogArgument = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201107696504902323415044651969080112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145081604658431908133649388993776065761804561 : Int) * 1 * (201107696504902323415044651969080112200000000 : Int) = (145081604658431908133649388993776065761804561 : Int) * 25138462063112790426880581496135014025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK) = N3.frac (145081604658431908133649388993776065761804561) (201107696504902323415044651969080112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201107696504902323415044651969080112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793201424266 : Int)-1) * 201107696504902323415044651969080112200000000 < (145081604658431908133649388993776065761804561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4686308165457181368959059664951819291086335 rfl
  have hInt18 : (145081604658431908133649388993776065761804561 : Int) * 1099511627776 ≤ (793201424266 : Int) * 201107696504902323415044651969080112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196421388339445142046085592304128292908913664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK)) = N3.frac (793201424266) 1099511627776 := root129_rup_cert (793201424266 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082E0LogUp = N3.frac (396600712133) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793201424266 : Int) * 549755813888 = (396600712133 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082E0LogArgument / pow2z q11EdgeS001G028082E0LogK)) = q11EdgeS001G028082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082E0LogY_exact : logCoordinate q11EdgeS001G028082E0LogDown = q11EdgeS001G028082E0LogY := by
  have hBridge1 : q11EdgeS001G028082E0LogDown = N3.frac (793201424265) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793201424265 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306310203511 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082E0LogDown - (1 : Rat)) = N3.frac (-306310203511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793201424265 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892713052041 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082E0LogDown + (1 : Rat)) = N3.frac (1892713052041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306310203511 : Int) * 1099511627776 * (1892713052041 : Int) = (-306310203511 : Int) * 1099511627776 * (1892713052041 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082E0LogDown - (1 : Rat)) / (q11EdgeS001G028082E0LogDown + (1 : Rat))) = N3.frac (-306310203511) (1892713052041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082E0LogDown = ((q11EdgeS001G028082E0LogDown - (1 : Rat)) / (q11EdgeS001G028082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082E0LogDown = N3.frac (-306310203511) (1892713052041) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt23 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306310203511 : Int) * 1892713052041 = (-306310203511 : Int) * 1892713052041 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082E0LogDown = q11EdgeS001G028082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082E0LogH0 : Rat := ((294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764 : Rat) / 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495)
def q11EdgeS001G028082E0LogH1 : Rat := ((27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589 : Rat) / 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895)
def q11EdgeS001G028082E0LogH2 : Rat := ((4638306616855025486656535498054146658855656278528287240983047505123640765344 : Rat) / 22756939816588120814545533325413276970022626609651427932877932443771794039295)
def q11EdgeS001G028082E0LogH3 : Rat := ((185276380539329419887381658810889567796741522113657 : Rat) / 1270498927052714273528092928711385607119395864982339)
def q11EdgeS001G028082E0LogH4 : Rat := ((40250423138004481047466580 : Rat) / 354653907039269360252302419)
def q11EdgeS001G028082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082E0LogP1 : Rat := ((93825940774950236727121 : Rat) / 3582362697366357174265681)
def q11EdgeS001G028082E0LogP2 : Rat := ((8803307162304469428837172040900877629816948641 : Rat) / 12833322495481962358869625542539248556761574393761)
def q11EdgeS001G028082E0LogP3 : Rat := ((825978576434074379771319168573383084676797377559199569212958788792561 : Rat) / 45973615791087112756657643081642983777823488100305915015915015037922816241)
def q11EdgeS001G028082E0LogP4 : Rat := ((77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881 : Rat) / 164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121)
def q11EdgeS001G028082E0LogP5 : Rat := ((7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601 : Rat) / 589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401)
def q11EdgeS001G028082E0LogP6 : Rat := ((682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721 : Rat) / 2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081)
theorem q11EdgeS001G028082E0LogH6_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 6 0 = q11EdgeS001G028082E0LogH6 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082E0LogH5_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 5 1 = q11EdgeS001G028082E0LogH5 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3582362697366357174265681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH6)) = q11EdgeS001G028082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 5 0 q11EdgeS001G028082E0LogH6 q11EdgeS001G028082E0LogH5 q11EdgeS001G028082E0LogH6_exact hBridge32
theorem q11EdgeS001G028082E0LogH4_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 4 2 = q11EdgeS001G028082E0LogH4 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH4 = N3.frac (40250423138004481047466580) (354653907039269360252302419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39405989671029928916922491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (1 : Int) * (39405989671029928916922491 : Int) = (93825940774950236727121 : Int) * 3582362697366357174265681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH5) = N3.frac (93825940774950236727121) (39405989671029928916922491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39405989671029928916922491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354653907039269360252302419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39405989671029928916922491 + (93825940774950236727121 : Int) * 9) * (354653907039269360252302419 : Int) = (40250423138004481047466580 : Int) * 9 * 39405989671029928916922491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH5)) = N3.frac (40250423138004481047466580) (354653907039269360252302419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354653907039269360252302419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354653907039269360252302419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40250423138004481047466580 : Int) * 354653907039269360252302419 = (40250423138004481047466580 : Int) * 354653907039269360252302419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH5)) = q11EdgeS001G028082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 4 1 q11EdgeS001G028082E0LogH5 q11EdgeS001G028082E0LogH4 q11EdgeS001G028082E0LogH5_exact hBridge32
theorem q11EdgeS001G028082E0LogH3_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 3 3 = q11EdgeS001G028082E0LogH3 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH3 = N3.frac (185276380539329419887381658810889567796741522113657) (1270498927052714273528092928711385607119395864982339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH4 = N3.frac (40250423138004481047466580) (354653907039269360252302419) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354653907039269360252302419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (40250423138004481047466580 : Int) * (1270498927052714273528092928711385607119395864982339 : Int) = (3776533817513095097654097566405909636827827116180 : Int) * 3582362697366357174265681 * 354653907039269360252302419 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH4) = N3.frac (3776533817513095097654097566405909636827827116180) (1270498927052714273528092928711385607119395864982339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1270498927052714273528092928711385607119395864982339 + (3776533817513095097654097566405909636827827116180 : Int) * 7) * (1270498927052714273528092928711385607119395864982339 : Int) = (185276380539329419887381658810889567796741522113657 : Int) * 7 * 1270498927052714273528092928711385607119395864982339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH4)) = N3.frac (185276380539329419887381658810889567796741522113657) (1270498927052714273528092928711385607119395864982339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185276380539329419887381658810889567796741522113657 : Int) * 1270498927052714273528092928711385607119395864982339 = (185276380539329419887381658810889567796741522113657 : Int) * 1270498927052714273528092928711385607119395864982339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH4)) = q11EdgeS001G028082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 3 2 q11EdgeS001G028082E0LogH4 q11EdgeS001G028082E0LogH3 q11EdgeS001G028082E0LogH4_exact hBridge32
theorem q11EdgeS001G028082E0LogH2_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 2 4 = q11EdgeS001G028082E0LogH2 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH2 = N3.frac (4638306616855025486656535498054146658855656278528287240983047505123640765344) (22756939816588120814545533325413276970022626609651427932877932443771794039295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH3 = N3.frac (185276380539329419887381658810889567796741522113657) (1270498927052714273528092928711385607119395864982339) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1270498927052714273528092928711385607119395864982339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4551387963317624162909106665082655394004525321930285586575586488754358807859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (185276380539329419887381658810889567796741522113657 : Int) * (4551387963317624162909106665082655394004525321930285586575586488754358807859 : Int) = (17383730707480264749485766594298252970226191319600330881492203273856391497 : Int) * 3582362697366357174265681 * 1270498927052714273528092928711385607119395864982339 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH3) = N3.frac (17383730707480264749485766594298252970226191319600330881492203273856391497) (4551387963317624162909106665082655394004525321930285586575586488754358807859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4551387963317624162909106665082655394004525321930285586575586488754358807859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22756939816588120814545533325413276970022626609651427932877932443771794039295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4551387963317624162909106665082655394004525321930285586575586488754358807859 + (17383730707480264749485766594298252970226191319600330881492203273856391497 : Int) * 5) * (22756939816588120814545533325413276970022626609651427932877932443771794039295 : Int) = (4638306616855025486656535498054146658855656278528287240983047505123640765344 : Int) * 5 * 4551387963317624162909106665082655394004525321930285586575586488754358807859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH3)) = N3.frac (4638306616855025486656535498054146658855656278528287240983047505123640765344) (22756939816588120814545533325413276970022626609651427932877932443771794039295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22756939816588120814545533325413276970022626609651427932877932443771794039295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22756939816588120814545533325413276970022626609651427932877932443771794039295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4638306616855025486656535498054146658855656278528287240983047505123640765344 : Int) * 22756939816588120814545533325413276970022626609651427932877932443771794039295 = (4638306616855025486656535498054146658855656278528287240983047505123640765344 : Int) * 22756939816588120814545533325413276970022626609651427932877932443771794039295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH3)) = q11EdgeS001G028082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 2 3 q11EdgeS001G028082E0LogH3 q11EdgeS001G028082E0LogH2 q11EdgeS001G028082E0LogH3_exact hBridge32
theorem q11EdgeS001G028082E0LogH1_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 1 5 = q11EdgeS001G028082E0LogH1 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH1 = N3.frac (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589) (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH2 = N3.frac (4638306616855025486656535498054146658855656278528287240983047505123640765344) (22756939816588120814545533325413276970022626609651427932877932443771794039295) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22756939816588120814545533325413276970022626609651427932877932443771794039295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (4638306616855025486656535498054146658855656278528287240983047505123640765344 : Int) * (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) = (435193481929099420754280624473038503207616516589249862689402535208248694076331328615560218121694624 : Int) * 3582362697366357174265681 * 22756939816588120814545533325413276970022626609651427932877932443771794039295 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH2) = N3.frac (435193481929099420754280624473038503207616516589249862689402535208248694076331328615560218121694624) (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 + (435193481929099420754280624473038503207616516589249862689402535208248694076331328615560218121694624 : Int) * 3) * (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) = (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589 : Int) * 3 * 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH2)) = N3.frac (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589) (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589 : Int) * 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 = (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589 : Int) * 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH2)) = q11EdgeS001G028082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 1 4 q11EdgeS001G028082E0LogH2 q11EdgeS001G028082E0LogH1 q11EdgeS001G028082E0LogH2_exact hBridge32
theorem q11EdgeS001G028082E0LogH0_exact : hsum (q11EdgeS001G028082E0LogY ^ 2) 0 6 = q11EdgeS001G028082E0LogH0 := by
  have hBridge1 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt2 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge6 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge8 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082E0LogH0 = N3.frac (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764) (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082E0LogH1 = N3.frac (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589) (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895) := rfl
  have hInt19 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93825940774950236727121 : Int) * (27609730916981257415919801419116143081703865578129500742345204123170497690354814833067191939616339589 : Int) * (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) = (2590508977828995949517383328892035234153573909746970834476566063226039564059306855860246496625130614994768444277465462293269 : Int) * 3582362697366357174265681 * 81523612305156473985496562383929313735488747184620752638967404763886746988835450513354895164483934895 := rfl
  have hBridge23 : ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH1) = N3.frac (2590508977828995949517383328892035234153573909746970834476566063226039564059306855860246496625130614994768444277465462293269) (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 + (2590508977828995949517383328892035234153573909746970834476566063226039564059306855860246496625130614994768444277465462293269 : Int) * 1) * (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) = (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764 : Int) * 1 * 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH1)) = N3.frac (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764) (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764 : Int) * 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 = (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764 : Int) * 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082E0LogY ^ 2) * q11EdgeS001G028082E0LogH1)) = q11EdgeS001G028082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 0 5 q11EdgeS001G028082E0LogH1 q11EdgeS001G028082E0LogH0 q11EdgeS001G028082E0LogH1_exact hBridge32
theorem q11EdgeS001G028082E0LogP0_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082E0LogP0 := by
  have hBridge1 : q11EdgeS001G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082E0LogP1_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082E0LogP1 := by
  have hBridge1 : q11EdgeS001G028082E0LogP1 = N3.frac (93825940774950236727121) (3582362697366357174265681) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93825940774950236727121 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP0 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93825940774950236727121 : Int) * 3582362697366357174265681 = (93825940774950236727121 : Int) * 3582362697366357174265681 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP0 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 0 q11EdgeS001G028082E0LogP0 q11EdgeS001G028082E0LogP1 q11EdgeS001G028082E0LogP0_exact hBridge19
theorem q11EdgeS001G028082E0LogP2_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082E0LogP2 := by
  have hBridge1 : q11EdgeS001G028082E0LogP2 = N3.frac (8803307162304469428837172040900877629816948641) (12833322495481962358869625542539248556761574393761) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP1 = N3.frac (93825940774950236727121) (3582362697366357174265681) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12833322495481962358869625542539248556761574393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93825940774950236727121 : Int) * (93825940774950236727121 : Int) * (12833322495481962358869625542539248556761574393761 : Int) = (8803307162304469428837172040900877629816948641 : Int) * 3582362697366357174265681 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP1 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (8803307162304469428837172040900877629816948641) (12833322495481962358869625542539248556761574393761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12833322495481962358869625542539248556761574393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12833322495481962358869625542539248556761574393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8803307162304469428837172040900877629816948641 : Int) * 12833322495481962358869625542539248556761574393761 = (8803307162304469428837172040900877629816948641 : Int) * 12833322495481962358869625542539248556761574393761 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP1 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 1 q11EdgeS001G028082E0LogP1 q11EdgeS001G028082E0LogP2 q11EdgeS001G028082E0LogP1_exact hBridge19
theorem q11EdgeS001G028082E0LogP3_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082E0LogP3 := by
  have hBridge1 : q11EdgeS001G028082E0LogP3 = N3.frac (825978576434074379771319168573383084676797377559199569212958788792561) (45973615791087112756657643081642983777823488100305915015915015037922816241) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP2 = N3.frac (8803307162304469428837172040900877629816948641) (12833322495481962358869625542539248556761574393761) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (12833322495481962358869625542539248556761574393761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45973615791087112756657643081642983777823488100305915015915015037922816241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8803307162304469428837172040900877629816948641 : Int) * (93825940774950236727121 : Int) * (45973615791087112756657643081642983777823488100305915015915015037922816241 : Int) = (825978576434074379771319168573383084676797377559199569212958788792561 : Int) * 12833322495481962358869625542539248556761574393761 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP2 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (825978576434074379771319168573383084676797377559199569212958788792561) (45973615791087112756657643081642983777823488100305915015915015037922816241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45973615791087112756657643081642983777823488100305915015915015037922816241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45973615791087112756657643081642983777823488100305915015915015037922816241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (825978576434074379771319168573383084676797377559199569212958788792561 : Int) * 45973615791087112756657643081642983777823488100305915015915015037922816241 = (825978576434074379771319168573383084676797377559199569212958788792561 : Int) * 45973615791087112756657643081642983777823488100305915015915015037922816241 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP2 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 2 q11EdgeS001G028082E0LogP2 q11EdgeS001G028082E0LogP3 q11EdgeS001G028082E0LogP2_exact hBridge19
theorem q11EdgeS001G028082E0LogP4_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082E0LogP4 := by
  have hBridge1 : q11EdgeS001G028082E0LogP4 = N3.frac (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881) (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP3 = N3.frac (825978576434074379771319168573383084676797377559199569212958788792561) (45973615791087112756657643081642983777823488100305915015915015037922816241) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (45973615791087112756657643081642983777823488100305915015915015037922816241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (825978576434074379771319168573383084676797377559199569212958788792561 : Int) * (93825940774950236727121 : Int) * (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 : Int) = (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881 : Int) * 45973615791087112756657643081642983777823488100305915015915015037922816241 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP3 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881) (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881 : Int) * 164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 = (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881 : Int) * 164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP3 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 3 q11EdgeS001G028082E0LogP3 q11EdgeS001G028082E0LogP4 q11EdgeS001G028082E0LogP3_exact hBridge19
theorem q11EdgeS001G028082E0LogP5_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082E0LogP5 := by
  have hBridge1 : q11EdgeS001G028082E0LogP5 = N3.frac (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601) (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP4 = N3.frac (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881) (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77498216993881170051077353552074139710868480099965798605961314640626998431105109460031746881 : Int) * (93825940774950236727121 : Int) * (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 : Int) = (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601 : Int) * 164694166273043381788881944209958209566643933706304550785792736896740903007748384875464434675725121 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP4 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601) (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601 : Int) * 589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 = (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601 : Int) * 589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP4 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 4 q11EdgeS001G028082E0LogP4 q11EdgeS001G028082E0LogP5 q11EdgeS001G028082E0LogP4_exact hBridge19
theorem q11EdgeS001G028082E0LogP6_exact : (q11EdgeS001G028082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082E0LogP6 := by
  have hBridge1 : q11EdgeS001G028082E0LogP6 = N3.frac (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721) (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081) := rfl
  have hBridge2 : q11EdgeS001G028082E0LogP5 = N3.frac (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601) (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401) := rfl
  have hBridge3 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hInt4 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge8 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge10 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge9.trans hBridge8
  have hInt11 : (589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7271343117832136633680185035582092546208272612322785981191209290178013552966306818854249124032906248610957739859601 : Int) * (93825940774950236727121 : Int) * (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 : Int) = (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721 : Int) * 589994237730403016957054202795755718297891659725387719749126546392667357605588643107452599570552055763615865199449379872401 * 3582362697366357174265681 := rfl
  have hBridge15 : (q11EdgeS001G028082E0LogP5 * (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721) (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721 : Int) * 2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 = (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721 : Int) * 2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 := rfl
  have hBridge19 : (q11EdgeS001G028082E0LogP5 * (q11EdgeS001G028082E0LogY ^ 2)) = q11EdgeS001G028082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0LogY ^ 2) 5 q11EdgeS001G028082E0LogP5 q11EdgeS001G028082E0LogP6 q11EdgeS001G028082E0LogP5_exact hBridge19
def q11EdgeS001G028082E0LogPositive : QI := ⟨((1927331016827 : Rat) / 1099511627776), ((1927331017065 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082E0LogPositive_exact : logPos q11EdgeS001G028082E0LogArgument q11EdgeS001G028082E0LogK = q11EdgeS001G028082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082E0LogArgument q11EdgeS001G028082E0LogK q11EdgeS001G028082E0LogDown q11EdgeS001G028082E0LogUp q11EdgeS001G028082E0LogY q11EdgeS001G028082E0LogH0 q11EdgeS001G028082E0LogP6 q11EdgeS001G028082E0LogPositive
    q11EdgeS001G028082E0LogDown_exact q11EdgeS001G028082E0LogUp_exact q11EdgeS001G028082E0LogY_exact q11EdgeS001G028082E0LogH0_exact q11EdgeS001G028082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0LogDown = N3.frac (793201424265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082E0LogUp = N3.frac (396600712133) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082E0LogY = N3.frac (-306310203511) (1892713052041) := rfl
  have hBridge7 : q11EdgeS001G028082E0LogH0 = N3.frac (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764) (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495) := rfl
  have hBridge8 : q11EdgeS001G028082E0LogP6 = N3.frac (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721) (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793201424265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793201424264 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892713052041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892713052040 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306310203511 : Int) * 1 < (0 : Int) * 1892713052041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306310203510 rfl
  have hBridge16 : q11EdgeS001G028082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082E0LogY) = N3.frac (306310203511) (1892713052041) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306310203511) (1892713052041))
  have hInt18 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306310203511 : Int) * (294637656654378489343259213712791115791609945473813892110294206527596381578825685194049283284048398217984621718004908499131764 : Int) * (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) = (-90250520571806818459954474488390888581960808264415546613643215659552312279077307120183255488900555278124439218710433975265984197644423404 : Int) * 1892713052041 * 292047147676549493393741830383899080557456371564066921275817640464370342014766378338189036787423267602989853273727443036838495 := rfl
  have hBridge22 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0) = N3.frac (-90250520571806818459954474488390888581960808264415546613643215659552312279077307120183255488900555278124439218710433975265984197644423404) (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90250520571806818459954474488390888581960808264415546613643215659552312279077307120183255488900555278124439218710433975265984197644423404 : Int) * (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) = (-180501041143613636919908948976781777163921616528831093227286431319104624558154614240366510977801110556248878437420867950531968395288846808 : Int) * 1 * 552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) = N3.frac (-180501041143613636919908948976781777163921616528831093227286431319104624558154614240366510977801110556248878437420867950531968395288846808) (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4000387863921328257975201703485874425787510453906902309186294823074965908340259979120515488460178985536932416073548787245656473475082961601483137863689785385321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306310203511 : Int) * (682240608728060052351615392173349243381165452942869458467472425834060554918380900773375009022487608412011250685469728936412604580288938721 : Int) * (4000387863921328257975201703485874425787510453906902309186294823074965908340259979120515488460178985536932416073548787245656473475082961601483137863689785385321 : Int) = (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 1892713052041 * 2113573348906494332491154309350500056204050497350581084699425953238626181491285191221565473528575213271293504203840484518040410073657221648653370081 := rfl
  have hBridge32 : ((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) = N3.frac (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431) (4000387863921328257975201703485874425787510453906902309186294823074965908340259979120515488460178985536932416073548787245656473475082961601483137863689785385321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892713052041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306310203511 : Int) * (-306310203511 : Int) * (3582362697366357174265681 : Int) = (93825940774950236727121 : Int) * 1892713052041 * 1892713052041 := rfl
  have hBridge37 : (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) = N3.frac (93825940774950236727121) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082E0LogY ^ 2) = (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogY) := pow_two q11EdgeS001G028082E0LogY
  have hBridge39 : (q11EdgeS001G028082E0LogY ^ 2) = N3.frac (93825940774950236727121) (3582362697366357174265681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3582362697366357174265681 - (93825940774950236727121 : Int) * 1) * (3582362697366357174265681 : Int) = (3488536756591406937538560 : Int) * 1 * 3582362697366357174265681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2)) = N3.frac (3488536756591406937538560) (3582362697366357174265681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4000387863921328257975201703485874425787510453906902309186294823074965908340259979120515488460178985536932416073548787245656473475082961601483137863689785385321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3582362697366357174265681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3895613393409715694405845247449537329706241560842471270620498969435541374904779844221090785868193401783349676971777768484880602670888282046137221311546481704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3488536756591406937538560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 3582362697366357174265681 * (3895613393409715694405845247449537329706241560842471270620498969435541374904779844221090785868193401783349676971777768484880602670888282046137221311546481704960 : Int) = (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 4000387863921328257975201703485874425787510453906902309186294823074965908340259979120515488460178985536932416073548787245656473475082961601483137863689785385321 * (3488536756591406937538560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))) = N3.frac (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431) (3895613393409715694405845247449537329706241560842471270620498969435541374904779844221090785868193401783349676971777768484880602670888282046137221311546481704960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3895613393409715694405845247449537329706241560842471270620498969435541374904779844221090785868193401783349676971777768484880602670888282046137221311546481704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * (1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 : Int) = (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 1 * 3895613393409715694405845247449537329706241560842471270620498969435541374904779844221090785868193401783349676971777768484880602670888282046137221311546481704960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2)))) = N3.frac (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431) (1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G028082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G028082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G028082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396600712133 : Int) * 1099511627776 - (793201424265 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793201424265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793201424265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793201424265 : Int) = (1 : Int) * 1099511627776 * (793201424265 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) / q11EdgeS001G028082E0LogDown) = N3.frac (1) (793201424265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-180501041143613636919908948976781777163921616528831093227286431319104624558154614240366510977801110556248878437420867950531968395288846808 : Int) * 1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 - (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295) * (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) = (-6996494631548905579212646078183354944637027237465427328075527577034747744877604115775901723258789773712260888414109761237021904196550732240218785235242992242813 : Int) * 552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 * 1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) = N3.frac (-6996494631548905579212646078183354944637027237465427328075527577034747744877604115775901723258789773712260888414109761237021904196550732240218785235242992242813) (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6996494631548905579212646078183354944637027237465427328075527577034747744877604115775901723258789773712260888414109761237021904196550732240218785235242992242813 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280) * (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Int) = (3581748688854592761543587982072334954761613886292710327560948816745755619671039047270759440902561827806320033285705099528009224942164973892087502851560363420142882813140458003 : Int) * 21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogK : Rat) * L2.lo)) = N3.frac (3581748688854592761543587982072334954761613886292710327560948816745755619671039047270759440902561827806320033285705099528009224942164973892087502851560363420142882813140458003) (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-180501041143613636919908948976781777163921616528831093227286431319104624558154614240366510977801110556248878437420867950531968395288846808 : Int) * 1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 + (208977259702960597492052624906218683330562659635292837679477840931011942492546845710507996303999640508158841734287870921142550487253875558811718049431 : Int) * 552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295) * (2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920 : Int) = (-777388291883489540638612548150910799633357356021449868455453905342915027155037931215541235291957095002696533026068360342520971547934957946737058104598355017259 : Int) * 552761448218750633525061466715119375467636972682726827334323283851065610552091485034065881482729918548952003486471444110633561467047118295 * 1947806696704857847202922623724768664853120780421235635310249484717770687452389922110545392934096700891674838485888884242440301335444141023068610655773240852480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) = N3.frac (-777388291883489540638612548150910799633357356021449868455453905342915027155037931215541235291957095002696533026068360342520971547934957946737058104598355017259) (2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793201424265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-777388291883489540638612548150910799633357356021449868455453905342915027155037931215541235291957095002696533026068360342520971547934957946737058104598355017259 : Int) * 793201424265 + (1 : Int) * 2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920) * (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) = (-6996494626924393970649609926922989571359843095384578680586079556107537205071674587899413100260899414128237656382351504714141781944364660818442895047135173832579 : Int) * 2380652629305937368803572095663606145931592064959287998712527147988386395775143238135111035808340412200935913704975302962982590521098394583750524134833961041920 * 793201424265 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) / q11EdgeS001G028082E0LogDown)) = N3.frac (-6996494626924393970649609926922989571359843095384578680586079556107537205071674587899413100260899414128237656382351504714141781944364660818442895047135173832579) (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6996494626924393970649609926922989571359843095384578680586079556107537205071674587899413100260899414128237656382351504714141781944364660818442895047135173832579 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280) * (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Int) = (3581748689295620556250630082239764466998674489307061792159566466461285186986252037161065442154146760802466352674913268287575092549493427394911944773955828800238866714320774637 : Int) * 21425873663753436319232148860972455313384328584633591988412744331895477561976289143215999322275063709808423223344777726666843314689885551253754717213505649377280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) / q11EdgeS001G028082E0LogDown)) + ((q11EdgeS001G028082E0LogK : Rat) * L2.hi)) = N3.frac (3581748689295620556250630082239764466998674489307061792159566466461285186986252037161065442154146760802466352674913268287575092549493427394911944773955828800238866714320774637) (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927331016827 : Int) * 2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 ≤ (3581748688854592761543587982072334954761613886292710327560948816745755619671039047270759440902561827806320033285705099528009224942164973892087502851560363420142882813140458003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 918820489513754742383667400061443749622826995223370645617528915284972809450121090152720281118727585332940046539983278076318364169498828775545164905833812377279021400696291328 rfl
  have hInt115 : (3581748688854592761543587982072334954761613886292710327560948816745755619671039047270759440902561827806320033285705099528009224942164973892087502851560363420142882813140458003 : Int) * 1099511627776 < ((1927331016827 : Int)+1) * 2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124510052454918612645643671427170839437415522689836598150471146884624583774241201490040884717135881865281467527168528437166906777946616404752182850886315622720978599303708671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogK : Rat) * L2.lo))) = N3.frac (1927331016827) 1099511627776 := root129_rdn_cert (1927331016827 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927331017065 : Int)-1) * 2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 < (3581748689295620556250630082239764466998674489307061792159566466461285186986252037161065442154146760802466352674913268287575092549493427394911944773955828800238866714320774637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564670495737586205689008594772000956215061379588984390766812085697191217706441089689966956527818226053904933171382998403727447196159472696886555833553286684339691341125517311 rfl
  have hInt119 : (3581748689295620556250630082239764466998674489307061792159566466461285186986252037161065442154146760802466352674913268287575092549493427394911944773955828800238866714320774637 : Int) * 1099511627776 ≤ (1927331017065 : Int) * 2043330541968673355029311071488614589060242517913207243768000062169597393224362291642761165835863467198221514067151806513485270947445445180297347756720128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 478660046231087149340302476716613632845181138324222853001187976472406175517921201952794209308045241144316580895768808109757823751285972483410791923166841315660308658874482688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) / q11EdgeS001G028082E0LogDown)) + ((q11EdgeS001G028082E0LogK : Rat) * L2.hi))) = N3.frac (1927331017065) 1099511627776 := root129_rup_cert (1927331017065 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082E0LogPositive.lo = N3.frac (1927331016827) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082E0LogPositive.hi = N3.frac (1927331017065) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927331016827 : Int) * 1099511627776 = (1927331016827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogK : Rat) * L2.lo))) = q11EdgeS001G028082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927331017065 : Int) * 1099511627776 = (1927331017065 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082E0LogY * q11EdgeS001G028082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082E0LogY) * q11EdgeS001G028082E0LogP6) / ((1 : Rat) - (q11EdgeS001G028082E0LogY ^ 2))))) + ((q11EdgeS001G028082E0LogUp - q11EdgeS001G028082E0LogDown) / q11EdgeS001G028082E0LogDown)) + ((q11EdgeS001G028082E0LogK : Rat) * L2.hi))) = q11EdgeS001G028082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082E0LogValue : QI := ⟨((1927331016827 : Rat) / 1099511627776), ((1927331017065 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082E0LogValue_exact : logI q11EdgeS001G028082E0LogArgument = q11EdgeS001G028082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082E0LogArgument q11EdgeS001G028082E0LogK q11EdgeS001G028082E0LogPositive q11EdgeS001G028082E0LogValue q11EdgeS001G028082E0LogK_exact q11EdgeS001G028082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0LogArgument = N3.frac (145081604658431908133649388993776065761804561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (145081604658431908133649388993776065761804561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145081604658431908133649388993776065761804560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082E0LogPositive.lo = N3.frac (1927331016827) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082E0LogPositive.hi = N3.frac (1927331017065) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082E0LogValue.lo = N3.frac (1927331016827) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082E0LogValue.hi = N3.frac (1927331017065) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927331016827 : Int) * 1099511627776 = (1927331016827 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082E0LogPositive.lo = q11EdgeS001G028082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1927331017065 : Int) * 1099511627776 = (1927331017065 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082E0LogPositive.hi = q11EdgeS001G028082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082E0AtanMagnitude : Rat := ((12029923171461034079081 : Rat) / 602123863650000000000)
def q11EdgeS001G028082E0AtanReduced : Rat := ((602123863650000000000 : Rat) / 12029923171461034079081)
def q11EdgeS001G028082E0AtanRatio : Rat := ((602123863650000000000 : Rat) / 12029923171461034079081)
def q11EdgeS001G028082E0AtanDown : Rat := ((27516476207 : Rat) / 549755813888)
def q11EdgeS001G028082E0AtanUp : Rat := ((55032952415 : Rat) / 1099511627776)
def q11EdgeS001G028082E0AtanIndex : Nat := 0
theorem q11EdgeS001G028082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082E0AtanArgument = q11EdgeS001G028082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082E0AtanArgument = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (12029923171461034079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029923171461034079081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082E0AtanMagnitude = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029923171461034079081 : Int) * 602123863650000000000 = (12029923171461034079081 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082E0AtanArgument = q11EdgeS001G028082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082E0AtanMagnitude = q11EdgeS001G028082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G028082E0AtanMagnitude = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (12029923171461034079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11427799307811034079080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (12029923171461034079081 : Int) = (602123863650000000000 : Int) * 1 * (12029923171461034079081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082E0AtanMagnitude) = N3.frac (602123863650000000000) (12029923171461034079081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082E0AtanReduced = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hInt14 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 12029923171461034079081 = (602123863650000000000 : Int) * 12029923171461034079081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082E0AtanMagnitude) = q11EdgeS001G028082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082E0AtanIndex_exact : atIdx q11EdgeS001G028082E0AtanReduced = q11EdgeS001G028082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G028082E0AtanReduced = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12029923171461034079081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12029923171461034079080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 12029923171461034079081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7212932262261034079080 rfl
  have hBridge13 : q11EdgeS001G028082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082E0AtanIndex]
theorem q11EdgeS001G028082E0AtanRatio_exact : (q11EdgeS001G028082E0AtanReduced - (q11EdgeS001G028082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082E0AtanReduced * ((q11EdgeS001G028082E0AtanIndex : Rat) / 4)) = q11EdgeS001G028082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G028082E0AtanReduced = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 12029923171461034079081) * (12029923171461034079081 : Int) = (602123863650000000000 : Int) * 12029923171461034079081 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082E0AtanReduced - ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (12029923171461034079081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12029923171461034079081 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082E0AtanReduced * ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082E0AtanReduced * ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (12029923171461034079081 : Int) = (602123863650000000000 : Int) * 12029923171461034079081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082E0AtanReduced - ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082E0AtanReduced * ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (12029923171461034079081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082E0AtanRatio = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hInt35 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12029923171461034079081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 12029923171461034079081 = (602123863650000000000 : Int) * 12029923171461034079081 := rfl
  have hBridge38 : ((q11EdgeS001G028082E0AtanReduced - ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082E0AtanReduced * ((q11EdgeS001G028082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082E0AtanDown_exact : rdn q11EdgeS001G028082E0AtanRatio = q11EdgeS001G028082E0AtanDown := by
  have hBridge1 : q11EdgeS001G028082E0AtanRatio = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hInt2 : 0 < (12029923171461034079081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55032952414 : Int) * 12029923171461034079081 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5494725413103014148466 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((55032952414 : Int)+1) * 12029923171461034079081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6535197758358019930614 rfl
  have hBridge5 : (rdn q11EdgeS001G028082E0AtanRatio) = N3.frac (55032952414) 1099511627776 := root129_rdn_cert (55032952414 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55032952414 : Int) * 549755813888 = (27516476207 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082E0AtanRatio) = q11EdgeS001G028082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082E0AtanUp_exact : rup q11EdgeS001G028082E0AtanRatio = q11EdgeS001G028082E0AtanUp := by
  have hBridge1 : q11EdgeS001G028082E0AtanRatio = N3.frac (602123863650000000000) (12029923171461034079081) := rfl
  have hInt2 : 0 < (12029923171461034079081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55032952415 : Int)-1) * 12029923171461034079081 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5494725413103014148465 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (55032952415 : Int) * 12029923171461034079081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6535197758358019930615 rfl
  have hBridge5 : (rup q11EdgeS001G028082E0AtanRatio) = N3.frac (55032952415) 1099511627776 := root129_rup_cert (55032952415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082E0AtanUp = N3.frac (55032952415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55032952415 : Int) * 1099511627776 = (55032952415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082E0AtanRatio) = q11EdgeS001G028082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082E0AtanH0 : Rat := ((793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407 : Rat) / (315 * 2 ^ 390))
def q11EdgeS001G028082E0AtanH1 : Rat := ((874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297 : Rat) / (315 * 2 ^ 312))
def q11EdgeS001G028082E0AtanH2 : Rat := ((1736133859771215279591511359326769578831709847142320114878146449587969167 : Rat) / (315 * 2 ^ 234))
def q11EdgeS001G028082E0AtanH3 : Rat := ((820496098867886912059771206335455030383637129565 : Rat) / (63 * 2 ^ 156))
def q11EdgeS001G028082E0AtanH4 : Rat := ((301611963252234241498213 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G028082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082E0AtanP1 : Rat := ((757156462850397106849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G028082E0AtanP2 : Rat := ((573285909236124774156824855813149522708801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G028082E0AtanP3 : Rat := ((434067131239198035202829456520481806482698354864271595909678049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G028082E0AtanP4 : Rat := ((328656733728690292635585001007882259855581317126680145517413994379260873188642857601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G028082E0AtanP5 : Rat := ((248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G028082E0AtanP6 : Rat := ((188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G028082E0AtanH6_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 6 0 = q11EdgeS001G028082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082E0AtanH5_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 5 1 = q11EdgeS001G028082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-757156462850397106849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH6)) = q11EdgeS001G028082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 5 0 q11EdgeS001G028082E0AtanH6 q11EdgeS001G028082E0AtanH5 q11EdgeS001G028082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5865376c5cbfc0b : q11EdgeS001G028082E0AtanH4 = N3.frac (301611963252234241498213) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanH4_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 4 2 = q11EdgeS001G028082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH4 = N3.frac (301611963252234241498213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5865376c5cbfc0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-757156462850397106849 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-68832405713672464259 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH5) = N3.frac (-68832405713672464259) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-68832405713672464259 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301611963252234241498213 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH5)) = N3.frac (301611963252234241498213) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301611963252234241498213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301611963252234241498213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH5)) = q11EdgeS001G028082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 4 1 q11EdgeS001G028082E0AtanH5 q11EdgeS001G028082E0AtanH4 q11EdgeS001G028082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7145ac5953f7554 : q11EdgeS001G028082E0AtanH3 = N3.frac (820496098867886912059771206335455030383637129565) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanH3_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 3 3 = q11EdgeS001G028082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH3 = N3.frac (820496098867886912059771206335455030383637129565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7145ac5953f7554
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH4 = N3.frac (301611963252234241498213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b5865376c5cbfc0b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-757156462850397106849 : Int) * (301611963252234241498213 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-228367447249425632828787438207738310403560837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH4) = N3.frac (-228367447249425632828787438207738310403560837) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-228367447249425632828787438207738310403560837 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (820496098867886912059771206335455030383637129565 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH4)) = N3.frac (820496098867886912059771206335455030383637129565) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (820496098867886912059771206335455030383637129565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (820496098867886912059771206335455030383637129565 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH4)) = q11EdgeS001G028082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 3 2 q11EdgeS001G028082E0AtanH4 q11EdgeS001G028082E0AtanH3 q11EdgeS001G028082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb19ca1777d70a16 : q11EdgeS001G028082E0AtanH2 = N3.frac (1736133859771215279591511359326769578831709847142320114878146449587969167) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanH2_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 2 4 = q11EdgeS001G028082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH2 = N3.frac (1736133859771215279591511359326769578831709847142320114878146449587969167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb19ca1777d70a16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH3 = N3.frac (820496098867886912059771206335455030383637129565) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b7145ac5953f7554
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-757156462850397106849 : Int) * (820496098867886912059771206335455030383637129565 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-621243924001358968409423593408167037193922768923459404561930961890685 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH3) = N3.frac (-621243924001358968409423593408167037193922768923459404561930961890685) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-621243924001358968409423593408167037193922768923459404561930961890685 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1736133859771215279591511359326769578831709847142320114878146449587969167 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH3)) = N3.frac (1736133859771215279591511359326769578831709847142320114878146449587969167) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1736133859771215279591511359326769578831709847142320114878146449587969167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1736133859771215279591511359326769578831709847142320114878146449587969167 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH3)) = q11EdgeS001G028082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 2 3 q11EdgeS001G028082E0AtanH3 q11EdgeS001G028082E0AtanH2 q11EdgeS001G028082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8077e891b2f6b6e : q11EdgeS001G028082E0AtanH1 = N3.frac (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanH1_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 1 5 = q11EdgeS001G028082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH1 = N3.frac (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8077e891b2f6b6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH2 = N3.frac (1736133859771215279591511359326769578831709847142320114878146449587969167) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb19ca1777d70a16
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-757156462850397106849 : Int) * (1736133859771215279591511359326769578831709847142320114878146449587969167 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-1314524972299180701987878488874031450708251623508592196122223982929681153156137361734216524783 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH2) = N3.frac (-1314524972299180701987878488874031450708251623508592196122223982929681153156137361734216524783) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-1314524972299180701987878488874031450708251623508592196122223982929681153156137361734216524783 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH2)) = N3.frac (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH2)) = q11EdgeS001G028082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 1 4 q11EdgeS001G028082E0AtanH2 q11EdgeS001G028082E0AtanH1 q11EdgeS001G028082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44664a48d695361c : q11EdgeS001G028082E0AtanH0 = N3.frac (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanH0_exact : hsum (-q11EdgeS001G028082E0AtanDown ^ 2) 0 6 = q11EdgeS001G028082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge8 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (-757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082E0AtanH0 = N3.frac (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44664a48d695361c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082E0AtanH1 = N3.frac (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b8077e891b2f6b6e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-757156462850397106849 : Int) * (874773907729636595280345243182231328054307275124337270477469060475402628249059713233621326945297 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-662340717770391297308469141186948216491209503755637732928046606106561161898751918890114362096159518928718895687039153 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH1) = N3.frac (-662340717770391297308469141186948216491209503755637732928046606106561161898751918890114362096159518928718895687039153) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-662340717770391297308469141186948216491209503755637732928046606106561161898751918890114362096159518928718895687039153 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH1)) = N3.frac (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082E0AtanDown ^ 2)) * q11EdgeS001G028082E0AtanH1)) = q11EdgeS001G028082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082E0AtanDown ^ 2) 0 5 q11EdgeS001G028082E0AtanH1 q11EdgeS001G028082E0AtanH0 q11EdgeS001G028082E0AtanH1_exact hBridge33
theorem q11EdgeS001G028082E0AtanP0_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b50a91a4662f8cbb : q11EdgeS001G028082E0AtanP1 = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP1_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP1 = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b50a91a4662f8cbb
  have hBridge2 : q11EdgeS001G028082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP0 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (757156462850397106849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (757156462850397106849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP0 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 0 q11EdgeS001G028082E0AtanP0 q11EdgeS001G028082E0AtanP1 q11EdgeS001G028082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c3316df52302ecf : q11EdgeS001G028082E0AtanP2 = N3.frac (573285909236124774156824855813149522708801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP2_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP2 = N3.frac (573285909236124774156824855813149522708801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c3316df52302ecf
  have hBridge2 : q11EdgeS001G028082E0AtanP1 = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b50a91a4662f8cbb
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (757156462850397106849 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (573285909236124774156824855813149522708801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP1 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (573285909236124774156824855813149522708801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (573285909236124774156824855813149522708801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (573285909236124774156824855813149522708801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP1 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 1 q11EdgeS001G028082E0AtanP1 q11EdgeS001G028082E0AtanP2 q11EdgeS001G028082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_904a3561edce7c4e : q11EdgeS001G028082E0AtanP3 = N3.frac (434067131239198035202829456520481806482698354864271595909678049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP3_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP3 = N3.frac (434067131239198035202829456520481806482698354864271595909678049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_904a3561edce7c4e
  have hBridge2 : q11EdgeS001G028082E0AtanP2 = N3.frac (573285909236124774156824855813149522708801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c3316df52302ecf
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (573285909236124774156824855813149522708801 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (434067131239198035202829456520481806482698354864271595909678049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP2 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (434067131239198035202829456520481806482698354864271595909678049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (434067131239198035202829456520481806482698354864271595909678049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (434067131239198035202829456520481806482698354864271595909678049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP2 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 2 q11EdgeS001G028082E0AtanP2 q11EdgeS001G028082E0AtanP3 q11EdgeS001G028082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdc96c62392b421f : q11EdgeS001G028082E0AtanP4 = N3.frac (328656733728690292635585001007882259855581317126680145517413994379260873188642857601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP4_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP4 = N3.frac (328656733728690292635585001007882259855581317126680145517413994379260873188642857601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bdc96c62392b421f
  have hBridge2 : q11EdgeS001G028082E0AtanP3 = N3.frac (434067131239198035202829456520481806482698354864271595909678049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_904a3561edce7c4e
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (434067131239198035202829456520481806482698354864271595909678049 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (328656733728690292635585001007882259855581317126680145517413994379260873188642857601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP3 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (328656733728690292635585001007882259855581317126680145517413994379260873188642857601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (328656733728690292635585001007882259855581317126680145517413994379260873188642857601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (328656733728690292635585001007882259855581317126680145517413994379260873188642857601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP3 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 3 q11EdgeS001G028082E0AtanP3 q11EdgeS001G028082E0AtanP4 q11EdgeS001G028082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_81b5e2ea2dc43436 : q11EdgeS001G028082E0AtanP5 = N3.frac (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP5_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP5 = N3.frac (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_81b5e2ea2dc43436
  have hBridge2 : q11EdgeS001G028082E0AtanP4 = N3.frac (328656733728690292635585001007882259855581317126680145517413994379260873188642857601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bdc96c62392b421f
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (328656733728690292635585001007882259855581317126680145517413994379260873188642857601 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP4 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP4 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 4 q11EdgeS001G028082E0AtanP4 q11EdgeS001G028082E0AtanP5 q11EdgeS001G028082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0eb3f6cf5f62ee44 : q11EdgeS001G028082E0AtanP6 = N3.frac (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanP6_exact : (q11EdgeS001G028082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G028082E0AtanP6 = N3.frac (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eb3f6cf5f62ee44
  have hBridge2 : q11EdgeS001G028082E0AtanP5 = N3.frac (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_81b5e2ea2dc43436
  have hBridge3 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27516476207 : Int) * (27516476207 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (757156462850397106849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082E0AtanDown ^ 2) = (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanDown) := pow_two q11EdgeS001G028082E0AtanDown
  have hBridge10 : (q11EdgeS001G028082E0AtanDown ^ 2) = N3.frac (757156462850397106849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248844570001979945375024575626647221906538403854555513435195908749708225886851678849390327170618288809249 : Int) * (757156462850397106849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082E0AtanP5 * (q11EdgeS001G028082E0AtanDown ^ 2)) = N3.frac (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082E0AtanP5 * (q11EdgeS001G028082E0AtanDown ^ 2)) = q11EdgeS001G028082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082E0AtanDown ^ 2) 5 q11EdgeS001G028082E0AtanP5 q11EdgeS001G028082E0AtanP6 q11EdgeS001G028082E0AtanP5_exact hBridge19
def q11EdgeS001G028082E0AtanSeries : QI := ⟨((85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Rat) / (4095 * 2 ^ 507)), ((85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G028082E0AtanShifted : QI := ⟨((85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Rat) / (4095 * 2 ^ 507)), ((85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS001G028082E0AtanPositive : QI := ⟨((49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Rat) / (78105926513671875 * 2 ^ 507)), ((49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS001G028082E0AtanValue : QI := ⟨((836060880685 : Rat) / 549755813888), ((418030440343 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_76cfcf16284ab4ab : q11EdgeS001G028082E0AtanSeries.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f86c7bcf6ccfaea4 : q11EdgeS001G028082E0AtanSeries.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanSeries_exact : atser q11EdgeS001G028082E0AtanRatio = q11EdgeS001G028082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082E0AtanRatio q11EdgeS001G028082E0AtanDown q11EdgeS001G028082E0AtanUp q11EdgeS001G028082E0AtanH0 q11EdgeS001G028082E0AtanP6 q11EdgeS001G028082E0AtanSeries
    q11EdgeS001G028082E0AtanDown_exact q11EdgeS001G028082E0AtanUp_exact q11EdgeS001G028082E0AtanH0_exact q11EdgeS001G028082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0AtanDown = N3.frac (27516476207) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G028082E0AtanUp = N3.frac (55032952415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082E0AtanH0 = N3.frac (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_44664a48d695361c
  have hBridge7 : q11EdgeS001G028082E0AtanP6 = N3.frac (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eb3f6cf5f62ee44
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27516476207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27516476207 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (27516476207 : Int) * (793682104201542309622236979277708306093916334188827767092909548423487189751485014007221493336383739799732901388898371407 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (21839334736183433695424110998410612650119521917155539898432983147597999616766031630846771947569612223621029326022699290761764613249 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) = N3.frac (21839334736183433695424110998410612650119521917155539898432983147597999616766031630846771947569612223621029326022699290761764613249) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27516476207 : Int) * (188414274422227170819874070593163600876058311228925967649610758959956274095058709643439845900227833340724514518950462832446401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) = N3.frac (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat)) = N3.frac (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((21839334736183433695424110998410612650119521917155539898432983147597999616766031630846771947569612223621029326022699290761764613249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) - ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat))) = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((21839334736183433695424110998410612650119521917155539898432983147597999616766031630846771947569612223621029326022699290761764613249 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5184496899198382617813989546213024600364502876875342318994966161732848881897053440171833973349365671999207427902326461140649220719281007 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (85806940848781097731508214442991436336299646689025518643732067499451137910620802849292760515450172760075738991593567208204182621754206836554341721591626133 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) + ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat))) = N3.frac (85806940848781097731508214442991436336299646689025518643732067499451137910620802849292760515450172760075738991593567208204182621754206836554341721591626133) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55032952415 : Int) * 549755813888 - (27516476207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G028082E0AtanUp - q11EdgeS001G028082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((85806940848781097731508214442991436336299646689025518643732067499451137910620802849292760515450172760075738991593567208204182621754206836554341721591626133 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) + ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G028082E0AtanUp - q11EdgeS001G028082E0AtanDown)) = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082E0AtanSeries.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76cfcf16284ab4ab
  have hBridge52 : q11EdgeS001G028082E0AtanSeries.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f86c7bcf6ccfaea4
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) - ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat))) = q11EdgeS001G028082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanH0) + ((q11EdgeS001G028082E0AtanDown * q11EdgeS001G028082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G028082E0AtanUp - q11EdgeS001G028082E0AtanDown)) = q11EdgeS001G028082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_33b86f302ded14d9 : q11EdgeS001G028082E0AtanShifted.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aab452cb260bfd67 : q11EdgeS001G028082E0AtanShifted.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanShifted_exact : atanS q11EdgeS001G028082E0AtanReduced = q11EdgeS001G028082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082E0AtanReduced q11EdgeS001G028082E0AtanRatio q11EdgeS001G028082E0AtanIndex q11EdgeS001G028082E0AtanSeries q11EdgeS001G028082E0AtanShifted
    q11EdgeS001G028082E0AtanIndex_exact q11EdgeS001G028082E0AtanRatio_exact q11EdgeS001G028082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0AtanSeries.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76cfcf16284ab4ab
  have hBridge5 : q11EdgeS001G028082E0AtanSeries.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f86c7bcf6ccfaea4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082E0AtanSeries.lo) = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082E0AtanSeries.hi) = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082E0AtanShifted.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33b86f302ded14d9
  have hBridge17 : q11EdgeS001G028082E0AtanShifted.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aab452cb260bfd67
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082E0AtanSeries.lo) = q11EdgeS001G028082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082E0AtanSeries.hi) = q11EdgeS001G028082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_edda6b5d2949ff2e : q11EdgeS001G028082E0AtanPositive.lo = N3.frac (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f8df09ba74b6c366 : q11EdgeS001G028082E0AtanPositive.hi = N3.frac (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G028082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082E0AtanPositive_exact : atanP q11EdgeS001G028082E0AtanMagnitude = q11EdgeS001G028082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082E0AtanMagnitude q11EdgeS001G028082E0AtanReduced q11EdgeS001G028082E0AtanShifted q11EdgeS001G028082E0AtanPositive
    q11EdgeS001G028082E0AtanReduced_exact q11EdgeS001G028082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0AtanMagnitude = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (12029923171461034079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11427799307811034079080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082E0AtanShifted.lo = N3.frac (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33b86f302ded14d9
  have hBridge24 : q11EdgeS001G028082E0AtanShifted.hi = N3.frac (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aab452cb260bfd67
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (85806940850341590933845127063536802627315639855778510513142841042269527528499940699691556928339900969553888359501219952703958027120034407404767201124006293 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082E0AtanShifted.hi) = N3.frac (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (85806940848781094465275167948010387113486232574820020414095255067985476943792120957597964920306505451820335781493193848703503043288536317945332668444591723 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082E0AtanShifted.lo) = N3.frac (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082E0AtanPositive.lo = N3.frac (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edda6b5d2949ff2e
  have hBridge46 : q11EdgeS001G028082E0AtanPositive.hi = N3.frac (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8df09ba74b6c366
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082E0AtanShifted.hi) = q11EdgeS001G028082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082E0AtanShifted.lo) = q11EdgeS001G028082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082E0AtanValue_exact : atanI q11EdgeS001G028082E0AtanArgument = q11EdgeS001G028082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082E0AtanArgument q11EdgeS001G028082E0AtanMagnitude q11EdgeS001G028082E0AtanPositive q11EdgeS001G028082E0AtanValue
    q11EdgeS001G028082E0AtanMagnitude_exact q11EdgeS001G028082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0AtanArgument = N3.frac (12029923171461034079081) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (12029923171461034079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029923171461034079081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082E0AtanPositive.lo = N3.frac (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_edda6b5d2949ff2e
  have hBridge10 : q11EdgeS001G028082E0AtanPositive.hi = N3.frac (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8df09ba74b6c366
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1672121761370 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5847482283160265271810932946832774318934922149927075758778573720292457759322606139806039684496553095356542693724371704244892515198129727572084986594311431109205752283136 rfl
  have hInt13 : (49769108621555117815352532553185211868232730455258633662920501235053296790630893304378177446615248418700224382786730924719636843404139958537085080442017744724378927850111 : Int) * 1099511627776 < ((1672121761370 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26878432119512344488208627132534946697488781899258349809908140518852239253072760809039153255138645936706154990607558204892667703442985224950816186448888568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS001G028082E0AtanPositive.lo) = N3.frac (1672121761370) 1099511627776 := root129_rdn_cert (1672121761370 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1672121761372 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5847550960944541578938925754294400825602965820917440747665060168769594962972561609759131326948949686496125586805045226577201437054228327322753857637451564562749170122751 rfl
  have hInt17 : (49769108621584881923574518584158658220748141352292406359552447063463516265136997387622500022406621988020361918568128853321121119328689204820814464266077631811517359496577 : Int) * 1099511627776 ≤ (1672121761372 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26878363441728068181080634325073320190820738228267984821021654070375102049422805339086061612686249345566572097526884682560358781586886625200147315405748435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS001G028082E0AtanPositive.hi) = N3.frac (1672121761372) 1099511627776 := root129_rup_cert (1672121761372 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082E0AtanValue.lo = N3.frac (836060880685) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G028082E0AtanValue.hi = N3.frac (418030440343) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672121761370 : Int) * 549755813888 = (836060880685 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082E0AtanPositive.lo) = q11EdgeS001G028082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672121761372 : Int) * 274877906944 = (418030440343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082E0AtanPositive.hi) = q11EdgeS001G028082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082E0 : EV := ⟨⟨((-125132748433 : Rat) / 1099511627776), ((-125132748147 : Rat) / 1099511627776)⟩, ⟨((1927331016827 : Rat) / 2199023255552), ((1927331017065 : Rat) / 2199023255552)⟩, ⟨((836060880685 : Rat) / 549755813888), ((418030440343 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G028082E0AtU_exact : edge q11EdgeS001G028082E0U q11EdgeS001G028082Y = q11EdgeS001G028082E0 := by
  refine q11Edge082_exact q11EdgeS001G028082E0U q11EdgeS001G028082Y q11EdgeS001G028082E0LogArgument q11EdgeS001G028082E0AtanArgument q11EdgeS001G028082E0LogValue q11EdgeS001G028082E0AtanValue q11EdgeS001G028082E0
    q11EdgeS001G028082E0LogArgument_exact q11EdgeS001G028082E0AtanArgument_exact q11EdgeS001G028082E0LogValue_exact q11EdgeS001G028082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082E0U = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (5013827087476470845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013827087476470844999 rfl
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (12029923171461034079081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029923171461034079081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082E0LogValue.lo = N3.frac (1927331016827) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082E0LogValue.hi = N3.frac (1927331017065) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927331016827 : Int) * (2199023255552 : Int) = (1927331016827 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) = N3.frac (1927331016827) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1927331017065 : Int) * (2199023255552 : Int) = (1927331017065 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) = N3.frac (1927331017065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082E0AtanValue.lo = N3.frac (836060880685) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G028082E0AtanValue.hi = N3.frac (418030440343) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927331016827 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271692238725 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271692238725) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441020894587092448230860495257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12029923171461034079081 : Int) * (-271692238725 : Int) * (441020894587092448230860495257600 : Int) = (-130737470325760015121961423224469 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) - (1 : Rat))) = N3.frac (-130737470325760015121961423224469) (441020894587092448230860495257600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (836060880685 : Int) * (4306844673702074689754497024 : Int) = (786581574569802904062890625 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.lo) = N3.frac (786581574569802904062890625) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441020894587092448230860495257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441020894587092448230860495257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130737470325760015121961423224469 : Int) * 4306844673702074689754497024 + (786581574569802904062890625 : Int) * 441020894587092448230860495257600) * (441020894587092448230860495257600 : Int) = (-50191517089812197745921423224469 : Int) * 441020894587092448230860495257600 * 4306844673702074689754497024 := rfl
  have hBridge57 : ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.lo)) = N3.frac (-50191517089812197745921423224469) (441020894587092448230860495257600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1927331017065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271692238487 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) - (1 : Rat)) = N3.frac (-271692238487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12029923171461034079081 : Int) * (-271692238487 : Int) * (11025522364677311205771512381440000 : Int) = (-3268436755280878663241309469790447 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3268436755280878663241309469790447) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (418030440343 : Int) * (2153422336851037344877248512 : Int) = (393290787285371861299921875 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.hi) = N3.frac (393290787285371861299921875) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3268436755280878663241309469790447 : Int) * 2153422336851037344877248512 + (393290787285371861299921875 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-1254787924379774733385709469790447 : Int) * 11025522364677311205771512381440000 * 2153422336851037344877248512 := rfl
  have hBridge77 : ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.hi)) = N3.frac (-1254787924379774733385709469790447) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441020894587092448230860495257600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-125132748433 : Int) * 441020894587092448230860495257600 ≤ (-50191517089812197745921423224469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96918803628280145660529508089856 rfl
  have hInt80 : (-50191517089812197745921423224469 : Int) * 1099511627776 < ((-125132748433 : Int)+1) * 441020894587092448230860495257600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344102090958812302570330987167743 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.lo))) = N3.frac (-125132748433) 1099511627776 := root129_rdn_cert (-125132748433 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-125132748147 : Int)-1) * 11025522364677311205771512381440000 < (-1254787924379774733385709469790447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10832882084507032073882950988464127 rfl
  have hInt84 : (-1254787924379774733385709469790447 : Int) * 1099511627776 ≤ (-125132748147 : Int) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192640280170279131888561392975872 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.hi))) = N3.frac (-125132748147) 1099511627776 := root129_rup_cert (-125132748147 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082E0.g.lo = N3.frac (-125132748433) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-125132748433 : Int) * 1099511627776 = (-125132748433 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.lo))) = q11EdgeS001G028082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082E0.g.hi = N3.frac (-125132748147) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-125132748147 : Int) * 1099511627776 = (-125132748147 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082E0AtanValue.hi))) = q11EdgeS001G028082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082E0.l.lo = N3.frac (1927331016827) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927331016827 : Int) * 2199023255552 = (1927331016827 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.lo) = q11EdgeS001G028082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082E0.l.hi = N3.frac (1927331017065) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1927331017065 : Int) * 2199023255552 = (1927331017065 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082E0LogValue.hi) = q11EdgeS001G028082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082E0.a.lo = N3.frac (836060880685) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836060880685 : Int) * 549755813888 = (836060880685 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G028082E0AtanValue.lo = q11EdgeS001G028082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082E0.a.hi = N3.frac (418030440343) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418030440343 : Int) * 274877906944 = (418030440343 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G028082E0AtanValue.hi = q11EdgeS001G028082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082E0_exact : edge (q11EdgeS001G028082X) q11EdgeS001G028082Y = q11EdgeS001G028082E0 := by
  rw [q11EdgeS001G028082E0U_exact]
  exact q11EdgeS001G028082E0AtU_exact

end Li2Lean.P0.Q11Data
end
