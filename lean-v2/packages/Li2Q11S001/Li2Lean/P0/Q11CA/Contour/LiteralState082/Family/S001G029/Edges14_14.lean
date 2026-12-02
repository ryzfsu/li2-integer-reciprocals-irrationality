/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082E0U : Rat := ((30074654939079212489 : Rat) / 12535586291083805000)
def q11EdgeS001G029082E0LogArgument : Rat := ((906817595568088942774324940960413575121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082E0AtanArgument : Rat := ((30074654939079212489 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082E0U_exact : q11EdgeS001G029082X = q11EdgeS001G029082E0U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082E0U = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30074654939079212489 : Int) * 12535586291083805000 = (30074654939079212489 : Int) * 12535586291083805000 := rfl
  have hBridge6 : q11EdgeS001G029082X = q11EdgeS001G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G029082E0LogArgument_exact : q11EdgeS001G029082E0U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082E0LogArgument := by
  have hBridge1 : q11EdgeS001G029082E0U = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30074654939079212489 : Int) * (30074654939079212489 : Int) * (157140923661208226299241533278025000000 : Int) = (904484869704681670268074940960413575121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082E0U * q11EdgeS001G029082E0U) = N3.frac (904484869704681670268074940960413575121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0U ^ 2) = (q11EdgeS001G029082E0U * q11EdgeS001G029082E0U) := pow_two q11EdgeS001G029082E0U
  have hBridge8 : (q11EdgeS001G029082E0U ^ 2) = N3.frac (904484869704681670268074940960413575121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((904484869704681670268074940960413575121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082E0U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082E0LogArgument = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 = (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082E0U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082E0AtanArgument_exact : q11EdgeS001G029082E0U / q11EdgeS001G029082Y = q11EdgeS001G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G029082E0U = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30074654939079212489 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (30074654939079212489 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082E0U / q11EdgeS001G029082Y) = N3.frac (30074654939079212489) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082E0AtanArgument = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30074654939079212489 : Int) * 1527326377500000000 = (30074654939079212489 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082E0U / q11EdgeS001G029082Y) = q11EdgeS001G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082E0LogK : Int := 3
def q11EdgeS001G029082E0LogDown : Rat := ((793122876085 : Rat) / 1099511627776)
def q11EdgeS001G029082E0LogUp : Rat := ((396561438043 : Rat) / 549755813888)
def q11EdgeS001G029082E0LogY : Rat := ((-306388751691 : Rat) / 1892634503861)
theorem q11EdgeS001G029082E0LogK_exact : logRed q11EdgeS001G029082E0LogArgument = q11EdgeS001G029082E0LogK := by
  have hBridge1 : q11EdgeS001G029082E0LogArgument = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (644293206495146714690014476230871281 : Int) * 906817595568088942774324940960413575121 + (-3718041123484961284939934499037112479 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082E0LogArgument.num = (906817595568088942774324940960413575121 : Int) ∧ q11EdgeS001G029082E0LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (644293206495146714690014476230871281) (-3718041123484961284939934499037112479) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 906817595568088942774324940960413575121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (906817595568088942774324940960413575121 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 906817595568088942774324940960413575121 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (906817595568088942774324940960413575121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082E0LogArgument / pow2z (3 : Int)) = N3.frac (906817595568088942774324940960413575121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1257127389289665810393932266224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257127389289665810393932266224199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (906817595568088942774324940960413575121 : Int) * 3 ≤ (4 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2308056770454396413252754242015559274637 rfl
  have hBridge42 : (q11EdgeS001G029082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1257127389289665810393932266224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257127389289665810393932266224199999999 rfl
  have hInt45 : (2 : Int) * 1257127389289665810393932266224200000000 ≤ (906817595568088942774324940960413575121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206198008124935207535110290432840725363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 906817595568088942774324940960413575121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G029082E0LogDown_exact : rdn (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK) = q11EdgeS001G029082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogArgument = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906817595568088942774324940960413575121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK) = N3.frac (906817595568088942774324940960413575121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257127389289665810393932266224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793122876085 : Int) * 1257127389289665810393932266224200000000 ≤ (906817595568088942774324940960413575121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340744203217083434520019331201366160896 rfl
  have hInt18 : (906817595568088942774324940960413575121 : Int) * 1099511627776 < ((793122876085 : Int)+1) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916383186072582375873912935022833839103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK)) = N3.frac (793122876085) 1099511627776 := root129_rdn_cert (793122876085 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082E0LogDown = N3.frac (793122876085) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793122876085 : Int) * 1099511627776 = (793122876085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK)) = q11EdgeS001G029082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082E0LogUp_exact : rup (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK) = q11EdgeS001G029082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G029082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogArgument = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (906817595568088942774324940960413575121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (906817595568088942774324940960413575121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK) = N3.frac (906817595568088942774324940960413575121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257127389289665810393932266224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793122876086 : Int)-1) * 1257127389289665810393932266224200000000 < (906817595568088942774324940960413575121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340744203217083434520019331201366160895 rfl
  have hInt18 : (906817595568088942774324940960413575121 : Int) * 1099511627776 ≤ (793122876086 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916383186072582375873912935022833839104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK)) = N3.frac (793122876086) 1099511627776 := root129_rup_cert (793122876086 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082E0LogUp = N3.frac (396561438043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793122876086 : Int) * 549755813888 = (396561438043 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082E0LogArgument / pow2z q11EdgeS001G029082E0LogK)) = q11EdgeS001G029082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082E0LogY_exact : logCoordinate q11EdgeS001G029082E0LogDown = q11EdgeS001G029082E0LogY := by
  have hBridge1 : q11EdgeS001G029082E0LogDown = N3.frac (793122876085) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793122876085 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306388751691 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082E0LogDown - (1 : Rat)) = N3.frac (-306388751691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793122876085 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892634503861 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082E0LogDown + (1 : Rat)) = N3.frac (1892634503861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306388751691 : Int) * 1099511627776 * (1892634503861 : Int) = (-306388751691 : Int) * 1099511627776 * (1892634503861 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082E0LogDown - (1 : Rat)) / (q11EdgeS001G029082E0LogDown + (1 : Rat))) = N3.frac (-306388751691) (1892634503861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082E0LogDown = ((q11EdgeS001G029082E0LogDown - (1 : Rat)) / (q11EdgeS001G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082E0LogDown = N3.frac (-306388751691) (1892634503861) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt23 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306388751691 : Int) * 1892634503861 = (-306388751691 : Int) * 1892634503861 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082E0LogDown = q11EdgeS001G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082E0LogH0 : Rat := ((20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732 : Rat) / 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035)
def q11EdgeS001G029082E0LogH1 : Rat := ((5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811 : Rat) / 17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505)
def q11EdgeS001G029082E0LogH2 : Rat := ((327883157570985042674233747648225514729091932914409742916424669704712537632 : Rat) / 1608675931192193684470603979864537140925193277504513006118377286905827300635)
def q11EdgeS001G029082E0LogH3 : Rat := ((13098338057274693595551127714487162976452403154421 : Rat) / 89818345964217317223433980848151149623878381779287)
def q11EdgeS001G029082E0LogH4 : Rat := ((3658871420156530287383260 : Rat) / 32238588286846562615165889)
def q11EdgeS001G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082E0LogP1 : Rat := ((93874067162769255359481 : Rat) / 3582065365205173623907321)
def q11EdgeS001G029082E0LogP2 : Rat := ((8812340485680112992805887448733934242536589361 : Rat) / 12831192280602473889061997264021592803411197397041)
def q11EdgeS001G029082E0LogP3 : Rat := ((827250242613925566482589526644515766668600435460994562972191735081641 : Rat) / 45962169462634105270588685138986775455005522214414657317667922483023637161)
def q11EdgeS001G029082E0LogP4 : Rat := ((77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321 : Rat) / 164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681)
def q11EdgeS001G029082E0LogP5 : Rat := ((7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401 : Rat) / 589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601)
def q11EdgeS001G029082E0LogP6 : Rat := ((684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881 : Rat) / 2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921)
theorem q11EdgeS001G029082E0LogH6_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 6 0 = q11EdgeS001G029082E0LogH6 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082E0LogH5_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 5 1 = q11EdgeS001G029082E0LogH5 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3582065365205173623907321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH6)) = q11EdgeS001G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 5 0 q11EdgeS001G029082E0LogH6 q11EdgeS001G029082E0LogH5 q11EdgeS001G029082E0LogH6_exact hBridge32
theorem q11EdgeS001G029082E0LogH4_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 4 2 = q11EdgeS001G029082E0LogH4 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH4 = N3.frac (3658871420156530287383260) (32238588286846562615165889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (1 : Int) * (3582065365205173623907321 : Int) = (8534006105706295941771 : Int) * 3582065365205173623907321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH5) = N3.frac (8534006105706295941771) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32238588286846562615165889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3582065365205173623907321 + (8534006105706295941771 : Int) * 9) * (32238588286846562615165889 : Int) = (3658871420156530287383260 : Int) * 9 * 3582065365205173623907321 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH5)) = N3.frac (3658871420156530287383260) (32238588286846562615165889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32238588286846562615165889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32238588286846562615165889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3658871420156530287383260 : Int) * 32238588286846562615165889 = (3658871420156530287383260 : Int) * 32238588286846562615165889 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH5)) = q11EdgeS001G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 4 1 q11EdgeS001G029082E0LogH5 q11EdgeS001G029082E0LogH4 q11EdgeS001G029082E0LogH5_exact hBridge32
theorem q11EdgeS001G029082E0LogH3_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 3 3 = q11EdgeS001G029082E0LogH3 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH3 = N3.frac (13098338057274693595551127714487162976452403154421) (89818345964217317223433980848151149623878381779287) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH4 = N3.frac (3658871420156530287383260) (32238588286846562615165889) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32238588286846562615165889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (3658871420156530287383260 : Int) * (12831192280602473889061997264021592803411197397041 : Int) = (38163682381745672355590064352224310434457965340 : Int) * 3582065365205173623907321 * 32238588286846562615165889 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH4) = N3.frac (38163682381745672355590064352224310434457965340) (12831192280602473889061997264021592803411197397041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (89818345964217317223433980848151149623878381779287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12831192280602473889061997264021592803411197397041 + (38163682381745672355590064352224310434457965340 : Int) * 7) * (89818345964217317223433980848151149623878381779287 : Int) = (13098338057274693595551127714487162976452403154421 : Int) * 7 * 12831192280602473889061997264021592803411197397041 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH4)) = N3.frac (13098338057274693595551127714487162976452403154421) (89818345964217317223433980848151149623878381779287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (89818345964217317223433980848151149623878381779287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89818345964217317223433980848151149623878381779287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13098338057274693595551127714487162976452403154421 : Int) * 89818345964217317223433980848151149623878381779287 = (13098338057274693595551127714487162976452403154421 : Int) * 89818345964217317223433980848151149623878381779287 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH4)) = q11EdgeS001G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 3 2 q11EdgeS001G029082E0LogH4 q11EdgeS001G029082E0LogH3 q11EdgeS001G029082E0LogH4_exact hBridge32
theorem q11EdgeS001G029082E0LogH2_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 2 4 = q11EdgeS001G029082E0LogH2 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH2 = N3.frac (327883157570985042674233747648225514729091932914409742916424669704712537632) (1608675931192193684470603979864537140925193277504513006118377286905827300635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH3 = N3.frac (13098338057274693595551127714487162976452403154421) (89818345964217317223433980848151149623878381779287) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89818345964217317223433980848151149623878381779287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (321735186238438736894120795972907428185038655500902601223675457381165460127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (13098338057274693595551127714487162976452403154421 : Int) * (321735186238438736894120795972907428185038655500902601223675457381165460127 : Int) = (1229594266509261156022590335063617308810655482701428338549842464709415501 : Int) * 3582065365205173623907321 * 89818345964217317223433980848151149623878381779287 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH3) = N3.frac (1229594266509261156022590335063617308810655482701428338549842464709415501) (321735186238438736894120795972907428185038655500902601223675457381165460127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (321735186238438736894120795972907428185038655500902601223675457381165460127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1608675931192193684470603979864537140925193277504513006118377286905827300635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 321735186238438736894120795972907428185038655500902601223675457381165460127 + (1229594266509261156022590335063617308810655482701428338549842464709415501 : Int) * 5) * (1608675931192193684470603979864537140925193277504513006118377286905827300635 : Int) = (327883157570985042674233747648225514729091932914409742916424669704712537632 : Int) * 5 * 321735186238438736894120795972907428185038655500902601223675457381165460127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH3)) = N3.frac (327883157570985042674233747648225514729091932914409742916424669704712537632) (1608675931192193684470603979864537140925193277504513006118377286905827300635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1608675931192193684470603979864537140925193277504513006118377286905827300635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1608675931192193684470603979864537140925193277504513006118377286905827300635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (327883157570985042674233747648225514729091932914409742916424669704712537632 : Int) * 1608675931192193684470603979864537140925193277504513006118377286905827300635 = (327883157570985042674233747648225514729091932914409742916424669704712537632 : Int) * 1608675931192193684470603979864537140925193277504513006118377286905827300635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH3)) = q11EdgeS001G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 2 3 q11EdgeS001G029082E0LogH3 q11EdgeS001G029082E0LogH2 q11EdgeS001G029082E0LogH3_exact hBridge32
theorem q11EdgeS001G029082E0LogH1_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 1 5 = q11EdgeS001G029082E0LogH1 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH1 = N3.frac (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811) (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH2 = N3.frac (327883157570985042674233747648225514729091932914409742916424669704712537632) (1608675931192193684470603979864537140925193277504513006118377286905827300635) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1608675931192193684470603979864537140925193277504513006118377286905827300635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (327883157570985042674233747648225514729091932914409742916424669704712537632 : Int) * (5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835 : Int) = (30779725555359504554743488379394123326924153902344382479306374599565954518202775773639871900488992 : Int) * 3582065365205173623907321 * 1608675931192193684470603979864537140925193277504513006118377286905827300635 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH2) = N3.frac (30779725555359504554743488379394123326924153902344382479306374599565954518202775773639871900488992) (5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835 + (30779725555359504554743488379394123326924153902344382479306374599565954518202775773639871900488992 : Int) * 3) * (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 : Int) = (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811 : Int) * 3 * 5762382336962738026009075419029700905798837903316104850370904991482632870335787252191275282844448835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH2)) = N3.frac (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811) (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811 : Int) * 17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 = (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811 : Int) * 17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH2)) = q11EdgeS001G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 1 4 q11EdgeS001G029082E0LogH2 q11EdgeS001G029082E0LogH1 q11EdgeS001G029082E0LogH2_exact hBridge32
theorem q11EdgeS001G029082E0LogH0_exact : hsum (q11EdgeS001G029082E0LogY ^ 2) 0 6 = q11EdgeS001G029082E0LogH0 := by
  have hBridge1 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt2 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge6 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge8 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082E0LogH0 = N3.frac (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732) (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082E0LogH1 = N3.frac (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811) (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505) := rfl
  have hInt19 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93874067162769255359481 : Int) * (5854721513628816539673305884167883275779610365023137997808824115281330733890395579512194898545915811 : Int) * (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) = (183202173529900532695498677938990884843378982970746028040725250494517323141025462012340868301768007929305323724458388884697 : Int) * 3582065365205173623907321 * 17287147010888214078027226257089102717396513709948314551112714974447898611007361756573825848533346505 := rfl
  have hBridge23 : ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH1) = N3.frac (183202173529900532695498677938990884843378982970746028040725250494517323141025462012340868301768007929305323724458388884697) (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 + (183202173529900532695498677938990884843378982970746028040725250494517323141025462012340868301768007929305323724458388884697 : Int) * 1) * (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) = (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732 : Int) * 1 * 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH1)) = N3.frac (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732) (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732 : Int) * 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 = (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732 : Int) * 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082E0LogY ^ 2) * q11EdgeS001G029082E0LogH1)) = q11EdgeS001G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 0 5 q11EdgeS001G029082E0LogH1 q11EdgeS001G029082E0LogH0 q11EdgeS001G029082E0LogH1_exact hBridge32
theorem q11EdgeS001G029082E0LogP0_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082E0LogP0 := by
  have hBridge1 : q11EdgeS001G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082E0LogP1_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082E0LogP1 := by
  have hBridge1 : q11EdgeS001G029082E0LogP1 = N3.frac (93874067162769255359481) (3582065365205173623907321) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93874067162769255359481 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP0 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93874067162769255359481 : Int) * 3582065365205173623907321 = (93874067162769255359481 : Int) * 3582065365205173623907321 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP0 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 0 q11EdgeS001G029082E0LogP0 q11EdgeS001G029082E0LogP1 q11EdgeS001G029082E0LogP0_exact hBridge19
theorem q11EdgeS001G029082E0LogP2_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082E0LogP2 := by
  have hBridge1 : q11EdgeS001G029082E0LogP2 = N3.frac (8812340485680112992805887448733934242536589361) (12831192280602473889061997264021592803411197397041) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP1 = N3.frac (93874067162769255359481) (3582065365205173623907321) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93874067162769255359481 : Int) * (93874067162769255359481 : Int) * (12831192280602473889061997264021592803411197397041 : Int) = (8812340485680112992805887448733934242536589361 : Int) * 3582065365205173623907321 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP1 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (8812340485680112992805887448733934242536589361) (12831192280602473889061997264021592803411197397041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8812340485680112992805887448733934242536589361 : Int) * 12831192280602473889061997264021592803411197397041 = (8812340485680112992805887448733934242536589361 : Int) * 12831192280602473889061997264021592803411197397041 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP1 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 1 q11EdgeS001G029082E0LogP1 q11EdgeS001G029082E0LogP2 q11EdgeS001G029082E0LogP1_exact hBridge19
theorem q11EdgeS001G029082E0LogP3_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082E0LogP3 := by
  have hBridge1 : q11EdgeS001G029082E0LogP3 = N3.frac (827250242613925566482589526644515766668600435460994562972191735081641) (45962169462634105270588685138986775455005522214414657317667922483023637161) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP2 = N3.frac (8812340485680112992805887448733934242536589361) (12831192280602473889061997264021592803411197397041) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (12831192280602473889061997264021592803411197397041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45962169462634105270588685138986775455005522214414657317667922483023637161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8812340485680112992805887448733934242536589361 : Int) * (93874067162769255359481 : Int) * (45962169462634105270588685138986775455005522214414657317667922483023637161 : Int) = (827250242613925566482589526644515766668600435460994562972191735081641 : Int) * 12831192280602473889061997264021592803411197397041 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP2 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (827250242613925566482589526644515766668600435460994562972191735081641) (45962169462634105270588685138986775455005522214414657317667922483023637161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45962169462634105270588685138986775455005522214414657317667922483023637161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45962169462634105270588685138986775455005522214414657317667922483023637161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (827250242613925566482589526644515766668600435460994562972191735081641 : Int) * 45962169462634105270588685138986775455005522214414657317667922483023637161 = (827250242613925566482589526644515766668600435460994562972191735081641 : Int) * 45962169462634105270588685138986775455005522214414657317667922483023637161 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP2 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 2 q11EdgeS001G029082E0LogP2 q11EdgeS001G029082E0LogP3 q11EdgeS001G029082E0LogP2_exact hBridge19
theorem q11EdgeS001G029082E0LogP4_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082E0LogP4 := by
  have hBridge1 : q11EdgeS001G029082E0LogP4 = N3.frac (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321) (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP3 = N3.frac (827250242613925566482589526644515766668600435460994562972191735081641) (45962169462634105270588685138986775455005522214414657317667922483023637161) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (45962169462634105270588685138986775455005522214414657317667922483023637161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (827250242613925566482589526644515766668600435460994562972191735081641 : Int) * (93874067162769255359481 : Int) * (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 : Int) = (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321 : Int) * 45962169462634105270588685138986775455005522214414657317667922483023637161 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP3 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321) (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321 : Int) * 164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 = (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321 : Int) * 164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP3 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 3 q11EdgeS001G029082E0LogP3 q11EdgeS001G029082E0LogP4 q11EdgeS001G029082E0LogP3_exact hBridge19
theorem q11EdgeS001G029082E0LogP5_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082E0LogP5 := by
  have hBridge1 : q11EdgeS001G029082E0LogP5 = N3.frac (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401) (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP4 = N3.frac (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321) (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77657344835556809747218225104646202550262810878793676581544065789888238632149526866338388321 : Int) * (93874067162769255359481 : Int) * (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 : Int) = (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401 : Int) * 164639495341792515028830726257991454451395368666174424296311571185218082009593921491179293795555681 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP4 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401) (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401 : Int) * 589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 = (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401 : Int) * 589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP4 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 4 q11EdgeS001G029082E0LogP4 q11EdgeS001G029082E0LogP5 q11EdgeS001G029082E0LogP4_exact hBridge19
theorem q11EdgeS001G029082E0LogP6_exact : (q11EdgeS001G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082E0LogP6 := by
  have hBridge1 : q11EdgeS001G029082E0LogP6 = N3.frac (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881) (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921) := rfl
  have hBridge2 : q11EdgeS001G029082E0LogP5 = N3.frac (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401) (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601) := rfl
  have hBridge3 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hInt4 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge8 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge10 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge9.trans hBridge8
  have hInt11 : (589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7290010804775392132594636138656885976944256182572905794510366148820880425367530488700961358277699619348061027021401 : Int) * (93874067162769255359481 : Int) * (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 : Int) = (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881 : Int) * 589749434008693486998564586152304919544865488812468981959586357867677206962143292898445262328368980531002433394879639040601 * 3582065365205173623907321 := rfl
  have hBridge15 : (q11EdgeS001G029082E0LogP5 * (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881) (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881 : Int) * 2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 = (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881 : Int) * 2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 := rfl
  have hBridge19 : (q11EdgeS001G029082E0LogP5 * (q11EdgeS001G029082E0LogY ^ 2)) = q11EdgeS001G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0LogY ^ 2) 5 q11EdgeS001G029082E0LogP5 q11EdgeS001G029082E0LogP6 q11EdgeS001G029082E0LogP5_exact hBridge19
def q11EdgeS001G029082E0LogPositive : QI := ⟨((1927222130343 : Rat) / 1099511627776), ((963611065291 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082E0LogPositive_exact : logPos q11EdgeS001G029082E0LogArgument q11EdgeS001G029082E0LogK = q11EdgeS001G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082E0LogArgument q11EdgeS001G029082E0LogK q11EdgeS001G029082E0LogDown q11EdgeS001G029082E0LogUp q11EdgeS001G029082E0LogY q11EdgeS001G029082E0LogH0 q11EdgeS001G029082E0LogP6 q11EdgeS001G029082E0LogPositive
    q11EdgeS001G029082E0LogDown_exact q11EdgeS001G029082E0LogUp_exact q11EdgeS001G029082E0LogY_exact q11EdgeS001G029082E0LogH0_exact q11EdgeS001G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0LogDown = N3.frac (793122876085) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082E0LogUp = N3.frac (396561438043) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082E0LogY = N3.frac (-306388751691) (1892634503861) := rfl
  have hBridge7 : q11EdgeS001G029082E0LogH0 = N3.frac (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732) (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035) := rfl
  have hBridge8 : q11EdgeS001G029082E0LogP6 = N3.frac (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881) (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793122876085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793122876084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892634503861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892634503860 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306388751691 : Int) * 1 < (0 : Int) * 1892634503861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306388751690 rfl
  have hBridge16 : q11EdgeS001G029082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082E0LogY) = N3.frac (306388751691) (1892634503861) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306388751691) (1892634503861))
  have hInt18 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306388751691 : Int) * (20824432363834172577645259193269663068913671091407160396626247775863219566816040713457925049794682326514390492545245755305732 : Int) * (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) = (-6380371836628812470592594736450033776424623793140393430541328503931997003037012481631406680057631733870643774158656488304939667536992812 : Int) * 1892634503861 * 20641230190304272044949760515330672184070292108436414368585522525368702243675015251445584181492914318585085168820787366421035 := rfl
  have hBridge22 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0) = N3.frac (-6380371836628812470592594736450033776424623793140393430541328503931997003037012481631406680057631733870643774158656488304939667536992812) (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6380371836628812470592594736450033776424623793140393430541328503931997003037012481631406680057631733870643774158656488304939667536992812 : Int) * (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) = (-12760743673257624941185189472900067552849247586280786861082657007863994006074024963262813360115263467741287548317312976609879335073985624 : Int) * 1 * 39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) = N3.frac (-12760743673257624941185189472900067552849247586280786861082657007863994006074024963262813360115263467741287548317312976609879335073985624) (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3998230175823625348415964146787258846206329160157454978990507052282404308452218928842402930834077873368847557729206910107463036120316738851977062701280594734981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306388751691 : Int) * (684342963904798711262323150587650684713535984995692974182988360174069435787114825546291744538558404351913917360789023833535635880935252881 : Int) * (3998230175823625348415964146787258846206329160157454978990507052282404308452218928842402930834077873368847557729206910107463036120316738851977062701280594734981 : Int) = (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 1892634503861 * 2112521021711895077251491111209930742478162880074979135707931251022889917864670096612373750882012782295470258671918028216851974945532940241380139921 := rfl
  have hBridge32 : ((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) = N3.frac (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771) (3998230175823625348415964146787258846206329160157454978990507052282404308452218928842402930834077873368847557729206910107463036120316738851977062701280594734981) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892634503861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306388751691 : Int) * (-306388751691 : Int) * (3582065365205173623907321 : Int) = (93874067162769255359481 : Int) * 1892634503861 * 1892634503861 := rfl
  have hBridge37 : (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) = N3.frac (93874067162769255359481) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082E0LogY ^ 2) = (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogY) := pow_two q11EdgeS001G029082E0LogY
  have hBridge39 : (q11EdgeS001G029082E0LogY ^ 2) = N3.frac (93874067162769255359481) (3582065365205173623907321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3582065365205173623907321 - (93874067162769255359481 : Int) * 1) * (3582065365205173623907321 : Int) = (3488191298042404368547840 : Int) * 1 * 3582065365205173623907321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2)) = N3.frac (3488191298042404368547840) (3582065365205173623907321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3998230175823625348415964146787258846206329160157454978990507052282404308452218928842402930834077873368847557729206910107463036120316738851977062701280594734981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3582065365205173623907321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3893449807574823287053589610514194070566522551327592277707084548155706977164159477635161417262142318283197500896306624585587586128929649968853568801049138954240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3488191298042404368547840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 3582065365205173623907321 * (3893449807574823287053589610514194070566522551327592277707084548155706977164159477635161417262142318283197500896306624585587586128929649968853568801049138954240 : Int) = (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 3998230175823625348415964146787258846206329160157454978990507052282404308452218928842402930834077873368847557729206910107463036120316738851977062701280594734981 * (3488191298042404368547840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))) = N3.frac (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771) (3893449807574823287053589610514194070566522551327592277707084548155706977164159477635161417262142318283197500896306624585587586128929649968853568801049138954240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3893449807574823287053589610514194070566522551327592277707084548155706977164159477635161417262142318283197500896306624585587586128929649968853568801049138954240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * (1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 : Int) = (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 1 * 3893449807574823287053589610514194070566522551327592277707084548155706977164159477635161417262142318283197500896306624585587586128929649968853568801049138954240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2)))) = N3.frac (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771) (1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G029082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G029082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396561438043 : Int) * 1099511627776 - (793122876085 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793122876085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793122876085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793122876085 : Int) = (1 : Int) * 1099511627776 * (793122876085 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) / q11EdgeS001G029082E0LogDown) = N3.frac (1) (793122876085) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12760743673257624941185189472900067552849247586280786861082657007863994006074024963262813360115263467741287548317312976609879335073985624 : Int) * 1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 - (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135) * (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) = (-4451191505228416296040699799420088614624241067476351631088664641460462419938647590454563845533570849149273710989039018239344248795860045691658512706008801227613 : Int) * 39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 * 1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) = N3.frac (-4451191505228416296040699799420088614624241067476351631088664641460462419938647590454563845533570849149273710989039018239344248795860045691658512706008801227613) (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4451191505228416296040699799420088614624241067476351631088664641460462419938647590454563845533570849149273710989039018239344248795860045691658512706008801227613 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840) * (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Int) = (2277900022590557332895830333208273805597953385003941617161538077003736768513401208802206673078741336807762631577327809143356265459051436633348958340958068814275599491702091059 : Int) * 13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogK : Rat) * L2.lo)) = N3.frac (2277900022590557332895830333208273805597953385003941617161538077003736768513401208802206673078741336807762631577327809143356265459051436633348958340958068814275599491702091059) (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12760743673257624941185189472900067552849247586280786861082657007863994006074024963262813360115263467741287548317312976609879335073985624 : Int) * 1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 + (209674986439310348108288732949200506369741706373438476371424894281716233898370793421607564743267576326079727006861882283171430860523661235805001371771 : Int) * 39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135) * (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) = (-4451191502292966485890354925904046353335433978299967741860525972260513899994620315877372737631064942743527642423922840143277896831460013644327255404738782022819 : Int) * 39066304460307220534422261883603634433453510572199896720953672009148633557055300015741321380379151669642265560005560323669652388459116135 * 1946724903787411643526794805257097035283261275663796138853542274077853488582079738817580708631071159141598750448153312292793793064464824984426784400524569477120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) = N3.frac (-4451191502292966485890354925904046353335433978299967741860525972260513899994620315877372737631064942743527642423922840143277896831460013644327255404738782022819) (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793122876085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4451191502292966485890354925904046353335433978299967741860525972260513899994620315877372737631064942743527642423922840143277896831460013644327255404738782022819 : Int) * 793122876085 + (1 : Int) * 13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840) * (2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968 : Int) = (-890238300455156988697403369082341363962816972304736259335428303762749591458294989379775026735048526253162661899157179579896365139484884255319309556306150343303 : Int) * 13627074326511881504687563636799679246982828929646572971974795918544974420074558171723064960417498113991191253137073186049556551451253774890987490803671986339840 * 793122876085 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) / q11EdgeS001G029082E0LogDown)) = N3.frac (-890238300455156988697403369082341363962816972304736259335428303762749591458294989379775026735048526253162661899157179579896365139484884255319309556306150343303) (2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-890238300455156988697403369082341363962816972304736259335428303762749591458294989379775026735048526253162661899157179579896365139484884255319309556306150343303 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968) * (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Int) = (2277900022872142201574358563588133485709287126846504232761406051231227592408197297145953205053395714973830670172003408688056506248259547821590023802959088371825167903759110861 : Int) * 2725414865302376300937512727359935849396565785929314594394959183708994884014911634344612992083499622798238250627414637209911310290250754978197498160734397267968 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) / q11EdgeS001G029082E0LogDown)) + ((q11EdgeS001G029082E0LogK : Rat) * L2.hi)) = N3.frac (2277900022872142201574358563588133485709287126846504232761406051231227592408197297145953205053395714973830670172003408688056506248259547821590023802959088371825167903759110861) (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927222130343 : Int) * 1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 ≤ (2277900022590557332895830333208273805597953385003941617161538077003736768513401208802206673078741336807762631577327809143356265459051436633348958340958068814275599491702091059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775387767206300202005660056472788404794135430175119937281021158113542575614211537002282667352882461930388999990340971364931187426611227924797966160600511399604345144065654784 rfl
  have hInt115 : (2277900022590557332895830333208273805597953385003941617161538077003736768513401208802206673078741336807762631577327809143356265459051436633348958340958068814275599491702091059 : Int) * 1099511627776 < ((1927222130343 : Int)+1) * 1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524191312089037618494481434158284521439425983556128248065085935558730528106888142155266710128339510915755795726619285788537569387511332089067265430020672600395654855934345215 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogK : Rat) * L2.lo))) = N3.frac (1927222130343) 1099511627776 := root129_rdn_cert (1927222130343 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927222130582 : Int)-1) * 1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 < (2277900022872142201574358563588133485709287126846504232761406051231227592408197297145953205053395714973830670172003408688056506248259547821590023802959088371825167903759110861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081404212735671567900236971960647360915501959553058858467584772783147160422737099312597739200595689347287561415885992960728292270773381038187335485695993946689692168550875135 rfl
  have hInt119 : (2277900022872142201574358563588133485709287126846504232761406051231227592408197297145953205053395714973830670172003408688056506248259547821590023802959088371825167903759110861 : Int) * 1099511627776 ≤ (1927222130582 : Int) * 1299579079295337820500141490631072926233561413731248185346107093672273103721099679157549377481221972846144795716960257153468756814122560013865231590621184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 218174866559666252599904518670425565318059454178189326878522320889125943298362579844951638280626283498857234301074264192740464543349178975677896104925190053310307831449124864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) / q11EdgeS001G029082E0LogDown)) + ((q11EdgeS001G029082E0LogK : Rat) * L2.hi))) = N3.frac (1927222130582) 1099511627776 := root129_rup_cert (1927222130582 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082E0LogPositive.lo = N3.frac (1927222130343) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082E0LogPositive.hi = N3.frac (963611065291) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927222130343 : Int) * 1099511627776 = (1927222130343 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogK : Rat) * L2.lo))) = q11EdgeS001G029082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927222130582 : Int) * 549755813888 = (963611065291 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082E0LogY * q11EdgeS001G029082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082E0LogY) * q11EdgeS001G029082E0LogP6) / ((1 : Rat) - (q11EdgeS001G029082E0LogY ^ 2))))) + ((q11EdgeS001G029082E0LogUp - q11EdgeS001G029082E0LogDown) / q11EdgeS001G029082E0LogDown)) + ((q11EdgeS001G029082E0LogK : Rat) * L2.hi))) = q11EdgeS001G029082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082E0LogValue : QI := ⟨((1927222130343 : Rat) / 1099511627776), ((963611065291 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082E0LogValue_exact : logI q11EdgeS001G029082E0LogArgument = q11EdgeS001G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082E0LogArgument q11EdgeS001G029082E0LogK q11EdgeS001G029082E0LogPositive q11EdgeS001G029082E0LogValue q11EdgeS001G029082E0LogK_exact q11EdgeS001G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0LogArgument = N3.frac (906817595568088942774324940960413575121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (906817595568088942774324940960413575121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 906817595568088942774324940960413575120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082E0LogPositive.lo = N3.frac (1927222130343) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082E0LogPositive.hi = N3.frac (963611065291) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G029082E0LogValue.lo = N3.frac (1927222130343) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082E0LogValue.hi = N3.frac (963611065291) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927222130343 : Int) * 1099511627776 = (1927222130343 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082E0LogPositive.lo = q11EdgeS001G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (963611065291 : Int) * 549755813888 = (963611065291 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G029082E0LogPositive.hi = q11EdgeS001G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082E0AtanMagnitude : Rat := ((30074654939079212489 : Rat) / 1527326377500000000)
def q11EdgeS001G029082E0AtanReduced : Rat := ((1527326377500000000 : Rat) / 30074654939079212489)
def q11EdgeS001G029082E0AtanRatio : Rat := ((1527326377500000000 : Rat) / 30074654939079212489)
def q11EdgeS001G029082E0AtanDown : Rat := ((55838150591 : Rat) / 1099511627776)
def q11EdgeS001G029082E0AtanUp : Rat := ((872471103 : Rat) / 17179869184)
def q11EdgeS001G029082E0AtanIndex : Nat := 0
theorem q11EdgeS001G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082E0AtanArgument = q11EdgeS001G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082E0AtanArgument = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (30074654939079212489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30074654939079212489 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082E0AtanMagnitude = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30074654939079212489 : Int) * 1527326377500000000 = (30074654939079212489 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082E0AtanArgument = q11EdgeS001G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082E0AtanMagnitude = q11EdgeS001G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G029082E0AtanMagnitude = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (30074654939079212489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28547328561579212488 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (30074654939079212489 : Int) = (1527326377500000000 : Int) * 1 * (30074654939079212489 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082E0AtanMagnitude) = N3.frac (1527326377500000000) (30074654939079212489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082E0AtanReduced = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hInt14 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 30074654939079212489 = (1527326377500000000 : Int) * 30074654939079212489 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082E0AtanMagnitude) = q11EdgeS001G029082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082E0AtanIndex_exact : atIdx q11EdgeS001G029082E0AtanReduced = q11EdgeS001G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G029082E0AtanReduced = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30074654939079212489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30074654939079212488 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 30074654939079212489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17856043919079212488 rfl
  have hBridge13 : q11EdgeS001G029082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082E0AtanIndex]
theorem q11EdgeS001G029082E0AtanRatio_exact : (q11EdgeS001G029082E0AtanReduced - (q11EdgeS001G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082E0AtanReduced * ((q11EdgeS001G029082E0AtanIndex : Rat) / 4)) = q11EdgeS001G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G029082E0AtanReduced = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 30074654939079212489) * (30074654939079212489 : Int) = (1527326377500000000 : Int) * 30074654939079212489 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082E0AtanReduced - ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (30074654939079212489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30074654939079212489 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082E0AtanReduced * ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082E0AtanReduced * ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (30074654939079212489 : Int) = (1527326377500000000 : Int) * 30074654939079212489 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082E0AtanReduced - ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082E0AtanReduced * ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (30074654939079212489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082E0AtanRatio = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hInt35 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30074654939079212489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 30074654939079212489 = (1527326377500000000 : Int) * 30074654939079212489 := rfl
  have hBridge38 : ((q11EdgeS001G029082E0AtanReduced - ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082E0AtanReduced * ((q11EdgeS001G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082E0AtanDown_exact : rdn q11EdgeS001G029082E0AtanRatio = q11EdgeS001G029082E0AtanDown := by
  have hBridge1 : q11EdgeS001G029082E0AtanRatio = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hInt2 : 0 < (30074654939079212489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55838150591 : Int) * 30074654939079212489 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9579463601530069001 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((55838150591 : Int)+1) * 30074654939079212489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20495191337549143487 rfl
  have hBridge5 : (rdn q11EdgeS001G029082E0AtanRatio) = N3.frac (55838150591) 1099511627776 := root129_rdn_cert (55838150591 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55838150591 : Int) * 1099511627776 = (55838150591 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082E0AtanRatio) = q11EdgeS001G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082E0AtanUp_exact : rup q11EdgeS001G029082E0AtanRatio = q11EdgeS001G029082E0AtanUp := by
  have hBridge1 : q11EdgeS001G029082E0AtanRatio = N3.frac (1527326377500000000) (30074654939079212489) := rfl
  have hInt2 : 0 < (30074654939079212489 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55838150592 : Int)-1) * 30074654939079212489 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9579463601530069000 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (55838150592 : Int) * 30074654939079212489 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20495191337549143488 rfl
  have hBridge5 : (rup q11EdgeS001G029082E0AtanRatio) = N3.frac (55838150592) 1099511627776 := root129_rup_cert (55838150592 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082E0AtanUp = N3.frac (872471103) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55838150592 : Int) * 17179869184 = (872471103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082E0AtanRatio) = q11EdgeS001G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082E0AtanH0 : Rat := ((8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G029082E0AtanH1 : Rat := ((2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G029082E0AtanH2 : Rat := ((1222173907769767099083262807173486544397596427963788883694206073343586727493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G029082E0AtanH3 : Rat := ((144399037769086876750019119329094326275426939445055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G029082E0AtanH4 : Rat := ((13270122924208112178924407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082E0AtanP1 : Rat := ((3117899061423193649281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082E0AtanP2 : Rat := ((9721294557223631884607879315073770031816961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082E0AtanP3 : Rat := ((30310015175785962739435559126529626669004546357260816204621255041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082E0AtanP4 : Rat := ((94503567868305809094270469749692329176862550423253043640991334933717705438259007275521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082E0AtanP5 : Rat := ((294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082E0AtanP6 : Rat := ((918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082E0AtanH6_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 6 0 = q11EdgeS001G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082E0AtanH5_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 5 1 = q11EdgeS001G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3117899061423193649281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH6)) = q11EdgeS001G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 5 0 q11EdgeS001G029082E0AtanH6 q11EdgeS001G029082E0AtanH5 q11EdgeS001G029082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9dd7f199307416b5 : q11EdgeS001G029082E0AtanH4 = N3.frac (13270122924208112178924407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanH4_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 4 2 = q11EdgeS001G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH4 = N3.frac (13270122924208112178924407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dd7f199307416b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3117899061423193649281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3117899061423193649281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH5) = N3.frac (-3117899061423193649281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3117899061423193649281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270122924208112178924407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH5)) = N3.frac (13270122924208112178924407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270122924208112178924407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270122924208112178924407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH5)) = q11EdgeS001G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 4 1 q11EdgeS001G029082E0AtanH5 q11EdgeS001G029082E0AtanH4 q11EdgeS001G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_537a470e8279a0d9 : q11EdgeS001G029082E0AtanH3 = N3.frac (144399037769086876750019119329094326275426939445055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanH3_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 3 3 = q11EdgeS001G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH3 = N3.frac (144399037769086876750019119329094326275426939445055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_537a470e8279a0d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH4 = N3.frac (13270122924208112178924407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9dd7f199307416b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3117899061423193649281 : Int) * (13270122924208112178924407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41374903810358878877954158545384667215768901367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH4) = N3.frac (-41374903810358878877954158545384667215768901367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41374903810358878877954158545384667215768901367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144399037769086876750019119329094326275426939445055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH4)) = N3.frac (144399037769086876750019119329094326275426939445055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144399037769086876750019119329094326275426939445055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144399037769086876750019119329094326275426939445055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH4)) = q11EdgeS001G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 3 2 q11EdgeS001G029082E0AtanH4 q11EdgeS001G029082E0AtanH3 q11EdgeS001G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_baad0a9ff15a57a7 : q11EdgeS001G029082E0AtanH2 = N3.frac (1222173907769767099083262807173486544397596427963788883694206073343586727493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanH2_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 2 4 = q11EdgeS001G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH2 = N3.frac (1222173907769767099083262807173486544397596427963788883694206073343586727493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baad0a9ff15a57a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH3 = N3.frac (144399037769086876750019119329094326275426939445055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_537a470e8279a0d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3117899061423193649281 : Int) * (144399037769086876750019119329094326275426939445055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-450221624330648263592472168271197414169982514203010856813404830439755455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH3) = N3.frac (-450221624330648263592472168271197414169982514203010856813404830439755455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-450221624330648263592472168271197414169982514203010856813404830439755455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222173907769767099083262807173486544397596427963788883694206073343586727493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH3)) = N3.frac (1222173907769767099083262807173486544397596427963788883694206073343586727493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222173907769767099083262807173486544397596427963788883694206073343586727493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222173907769767099083262807173486544397596427963788883694206073343586727493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH3)) = q11EdgeS001G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 2 3 q11EdgeS001G029082E0AtanH3 q11EdgeS001G029082E0AtanH2 q11EdgeS001G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8e0c7a6e3975b77a : q11EdgeS001G029082E0AtanH1 = N3.frac (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanH1_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 1 5 = q11EdgeS001G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH1 = N3.frac (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e0c7a6e3975b77a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH2 = N3.frac (1222173907769767099083262807173486544397596427963788883694206073343586727493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baad0a9ff15a57a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3117899061423193649281 : Int) * (1222173907769767099083262807173486544397596427963788883694206073343586727493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3810614879931273678505507125926932857909528708997020560627489381032478532676793588638279162382533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH2) = N3.frac (-3810614879931273678505507125926932857909528708997020560627489381032478532676793588638279162382533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3810614879931273678505507125926932857909528708997020560627489381032478532676793588638279162382533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH2)) = N3.frac (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH2)) = q11EdgeS001G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 1 4 q11EdgeS001G029082E0AtanH2 q11EdgeS001G029082E0AtanH1 q11EdgeS001G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33014c5451255a64 : q11EdgeS001G029082E0AtanH0 = N3.frac (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanH0_exact : hsum (-q11EdgeS001G029082E0AtanDown ^ 2) 0 6 = q11EdgeS001G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge8 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (-3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082E0AtanH0 = N3.frac (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33014c5451255a64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082E0AtanH1 = N3.frac (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8e0c7a6e3975b77a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3117899061423193649281 : Int) * (2463254411608719871487744563499905759508214194612936928728205567653631304743963041687882931249362747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7680178618001368810279896059839971005654646411036418437447549173763806538671489577563253173386403577194209620508664734907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH1) = N3.frac (-7680178618001368810279896059839971005654646411036418437447549173763806538671489577563253173386403577194209620508664734907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7680178618001368810279896059839971005654646411036418437447549173763806538671489577563253173386403577194209620508664734907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH1)) = N3.frac (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082E0AtanDown ^ 2)) * q11EdgeS001G029082E0AtanH1)) = q11EdgeS001G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082E0AtanDown ^ 2) 0 5 q11EdgeS001G029082E0AtanH1 q11EdgeS001G029082E0AtanH0 q11EdgeS001G029082E0AtanH1_exact hBridge33
theorem q11EdgeS001G029082E0AtanP0_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07b40498bde519b6 : q11EdgeS001G029082E0AtanP1 = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP1_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP1 = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07b40498bde519b6
  have hBridge2 : q11EdgeS001G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP0 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3117899061423193649281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3117899061423193649281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP0 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 0 q11EdgeS001G029082E0AtanP0 q11EdgeS001G029082E0AtanP1 q11EdgeS001G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43886299468fa97b : q11EdgeS001G029082E0AtanP2 = N3.frac (9721294557223631884607879315073770031816961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP2_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP2 = N3.frac (9721294557223631884607879315073770031816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43886299468fa97b
  have hBridge2 : q11EdgeS001G029082E0AtanP1 = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07b40498bde519b6
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3117899061423193649281 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9721294557223631884607879315073770031816961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP1 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (9721294557223631884607879315073770031816961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9721294557223631884607879315073770031816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9721294557223631884607879315073770031816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP1 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 1 q11EdgeS001G029082E0AtanP1 q11EdgeS001G029082E0AtanP2 q11EdgeS001G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3aaaf9a7a1e4284b : q11EdgeS001G029082E0AtanP3 = N3.frac (30310015175785962739435559126529626669004546357260816204621255041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP3_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP3 = N3.frac (30310015175785962739435559126529626669004546357260816204621255041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aaaf9a7a1e4284b
  have hBridge2 : q11EdgeS001G029082E0AtanP2 = N3.frac (9721294557223631884607879315073770031816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43886299468fa97b
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9721294557223631884607879315073770031816961 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30310015175785962739435559126529626669004546357260816204621255041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP2 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (30310015175785962739435559126529626669004546357260816204621255041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30310015175785962739435559126529626669004546357260816204621255041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30310015175785962739435559126529626669004546357260816204621255041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP2 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 2 q11EdgeS001G029082E0AtanP2 q11EdgeS001G029082E0AtanP3 q11EdgeS001G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6235a3aa766cff4 : q11EdgeS001G029082E0AtanP4 = N3.frac (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP4_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP4 = N3.frac (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6235a3aa766cff4
  have hBridge2 : q11EdgeS001G029082E0AtanP3 = N3.frac (30310015175785962739435559126529626669004546357260816204621255041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3aaaf9a7a1e4284b
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30310015175785962739435559126529626669004546357260816204621255041 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP3 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP3 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 3 q11EdgeS001G029082E0AtanP3 q11EdgeS001G029082E0AtanP4 q11EdgeS001G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98ffd727077e2d40 : q11EdgeS001G029082E0AtanP5 = N3.frac (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP5_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP5 = N3.frac (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98ffd727077e2d40
  have hBridge2 : q11EdgeS001G029082E0AtanP4 = N3.frac (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6235a3aa766cff4
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94503567868305809094270469749692329176862550423253043640991334933717705438259007275521 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP4 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP4 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 4 q11EdgeS001G029082E0AtanP4 q11EdgeS001G029082E0AtanP5 q11EdgeS001G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2fb2ab9c79a5b062 : q11EdgeS001G029082E0AtanP6 = N3.frac (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanP6_exact : (q11EdgeS001G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G029082E0AtanP6 = N3.frac (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fb2ab9c79a5b062
  have hBridge2 : q11EdgeS001G029082E0AtanP5 = N3.frac (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98ffd727077e2d40
  have hBridge3 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55838150591 : Int) * (55838150591 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3117899061423193649281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082E0AtanDown ^ 2) = (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanDown) := pow_two q11EdgeS001G029082E0AtanDown
  have hBridge10 : (q11EdgeS001G029082E0AtanDown ^ 2) = N3.frac (3117899061423193649281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (294652585557733763592134147482090255621249064302054990917400230956696405296122086275837742909977061410550401 : Int) * (3117899061423193649281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082E0AtanP5 * (q11EdgeS001G029082E0AtanDown ^ 2)) = N3.frac (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082E0AtanP5 * (q11EdgeS001G029082E0AtanDown ^ 2)) = q11EdgeS001G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082E0AtanDown ^ 2) 5 q11EdgeS001G029082E0AtanP5 q11EdgeS001G029082E0AtanP6 q11EdgeS001G029082E0AtanP5_exact hBridge19
def q11EdgeS001G029082E0AtanSeries : QI := ⟨((7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Rat) / (45045 * 2 ^ 520)), ((7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082E0AtanShifted : QI := ⟨((7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Rat) / (45045 * 2 ^ 520)), ((7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082E0AtanPositive : QI := ⟨((4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G029082E0AtanValue : QI := ⟨((1671318604859 : Rat) / 1099511627776), ((1671318604861 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8d8e7e315095e54 : q11EdgeS001G029082E0AtanSeries.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f027fe4730b6e86 : q11EdgeS001G029082E0AtanSeries.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanSeries_exact : atser q11EdgeS001G029082E0AtanRatio = q11EdgeS001G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082E0AtanRatio q11EdgeS001G029082E0AtanDown q11EdgeS001G029082E0AtanUp q11EdgeS001G029082E0AtanH0 q11EdgeS001G029082E0AtanP6 q11EdgeS001G029082E0AtanSeries
    q11EdgeS001G029082E0AtanDown_exact q11EdgeS001G029082E0AtanUp_exact q11EdgeS001G029082E0AtanH0_exact q11EdgeS001G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0AtanDown = N3.frac (55838150591) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082E0AtanUp = N3.frac (872471103) (17179869184) := rfl
  have hBridge6 : q11EdgeS001G029082E0AtanH0 = N3.frac (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33014c5451255a64
  have hBridge7 : q11EdgeS001G029082E0AtanP6 = N3.frac (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2fb2ab9c79a5b062
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55838150591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55838150591 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (55838150591 : Int) * (8939815648953136894347480034930596173546775925742223053520787121239580203749683249814157895942291182348210281265061399812933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (499182772462023649408412646871820569371913244724127684309605564024629054006597276171673221357477362885530806684612964429615812083393403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) = N3.frac (499182772462023649408412646871820569371913244724127684309605564024629054006597276171673221357477362885530806684612964429615812083393403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55838150591 : Int) * (918697019956375365744170473547226507458582062100672391841118985534940767514651057382076006736151788501001907653404926553967911681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) = N3.frac (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat)) = N3.frac (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((499182772462023649408412646871820569371913244724127684309605564024629054006597276171673221357477362885530806684612964429615812083393403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) - ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat))) = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((499182772462023649408412646871820569371913244724127684309605564024629054006597276171673221357477362885530806684612964429615812083393403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (51298342547827019922945693682305815673859289878908658817980561660249173268748206540917742288341173970152926673929099722821754941025465953471 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7845174250370013646664768210040282604797661170571582161927761690931779658826881686965230790902678649787282694986020918157285371500726700183665479170879571617079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) + ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat))) = N3.frac (7845174250370013646664768210040282604797661170571582161927761690931779658826881686965230790902678649787282694986020918157285371500726700183665479170879571617079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((872471103 : Int) * 1099511627776 - (55838150591 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082E0AtanUp - q11EdgeS001G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7845174250370013646664768210040282604797661170571582161927761690931779658826881686965230790902678649787282694986020918157285371500726700183665479170879571617079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) + ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G029082E0AtanUp - q11EdgeS001G029082E0AtanDown)) = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082E0AtanSeries.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8d8e7e315095e54
  have hBridge52 : q11EdgeS001G029082E0AtanSeries.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f027fe4730b6e86
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) - ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat))) = q11EdgeS001G029082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanH0) + ((q11EdgeS001G029082E0AtanDown * q11EdgeS001G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G029082E0AtanUp - q11EdgeS001G029082E0AtanDown)) = q11EdgeS001G029082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5a50e6dd72e8c2e3 : q11EdgeS001G029082E0AtanShifted.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_917906eb1a977d6a : q11EdgeS001G029082E0AtanShifted.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanShifted_exact : atanS q11EdgeS001G029082E0AtanReduced = q11EdgeS001G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082E0AtanReduced q11EdgeS001G029082E0AtanRatio q11EdgeS001G029082E0AtanIndex q11EdgeS001G029082E0AtanSeries q11EdgeS001G029082E0AtanShifted
    q11EdgeS001G029082E0AtanIndex_exact q11EdgeS001G029082E0AtanRatio_exact q11EdgeS001G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0AtanSeries.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8d8e7e315095e54
  have hBridge5 : q11EdgeS001G029082E0AtanSeries.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f027fe4730b6e86
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082E0AtanSeries.lo) = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082E0AtanSeries.hi) = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082E0AtanShifted.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a50e6dd72e8c2e3
  have hBridge17 : q11EdgeS001G029082E0AtanShifted.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_917906eb1a977d6a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082E0AtanSeries.lo) = q11EdgeS001G029082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082E0AtanSeries.hi) = q11EdgeS001G029082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_45cfa7ad9b6f604f : q11EdgeS001G029082E0AtanPositive.lo = N3.frac (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf9de8df0f5b7fa0 : q11EdgeS001G029082E0AtanPositive.hi = N3.frac (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082E0AtanPositive_exact : atanP q11EdgeS001G029082E0AtanMagnitude = q11EdgeS001G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082E0AtanMagnitude q11EdgeS001G029082E0AtanReduced q11EdgeS001G029082E0AtanShifted q11EdgeS001G029082E0AtanPositive
    q11EdgeS001G029082E0AtanReduced_exact q11EdgeS001G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0AtanMagnitude = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (30074654939079212489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28547328561579212488 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082E0AtanShifted.lo = N3.frac (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a50e6dd72e8c2e3
  have hBridge24 : q11EdgeS001G029082E0AtanShifted.hi = N3.frac (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_917906eb1a977d6a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7845174250510632810113752080102866652013694346814027765264105316422230384073206556940367133260997838199777690826915322269649132829052154248139019982501412594999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082E0AtanShifted.hi) = N3.frac (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7845174250370013291167254353599034538784003952192279542082882830094774050221589381438460038477607321227328636781685304997503521172065621028903737864400514063049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082E0AtanShifted.lo) = N3.frac (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082E0AtanPositive.lo = N3.frac (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cfa7ad9b6f604f
  have hBridge46 : q11EdgeS001G029082E0AtanPositive.hi = N3.frac (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9de8df0f5b7fa0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082E0AtanShifted.hi) = q11EdgeS001G029082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082E0AtanShifted.lo) = q11EdgeS001G029082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082E0AtanValue_exact : atanI q11EdgeS001G029082E0AtanArgument = q11EdgeS001G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082E0AtanArgument q11EdgeS001G029082E0AtanMagnitude q11EdgeS001G029082E0AtanPositive q11EdgeS001G029082E0AtanValue
    q11EdgeS001G029082E0AtanMagnitude_exact q11EdgeS001G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0AtanArgument = N3.frac (30074654939079212489) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (30074654939079212489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30074654939079212489 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082E0AtanPositive.lo = N3.frac (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45cfa7ad9b6f604f
  have hBridge10 : q11EdgeS001G029082E0AtanPositive.hi = N3.frac (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9de8df0f5b7fa0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1671318604859 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2430581219044289511532271300740914765458918834547014448678612241924665697687556201901509929127445724290170434497836529460266860821655202448160071744685225920112748749737951232 rfl
  have hInt13 : (4482639771883226537290947026047191884455083371662155350844827405801933892566501057508789992692805728083136724551169066256968612012290730714566296159362411958827770842181155557 : Int) * 1099511627776 < ((1671318604859 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 518416379609344699162611297131069310773053984733182620166884951593141239493415104592828097048961330887063379232682338511936965600532948153583598760583612479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G029082E0AtanPositive.lo) = N3.frac (1671318604859) 1099511627776 := root129_rdn_cert (1671318604859 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1671318604861 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2430588690579797052182896427203703960142035539299128911811878881944608170352357477506715486930788471447539925415919792823745153203317463049391015179487536825878453218101428223 rfl
  have hInt17 : (4482639771885908641777785552830282292775664611331159821991620328185525436036255299295736081035925522149415197481680885492665908012267073322921640588220577491574915403203593499 : Int) * 1099511627776 ≤ (1671318604861 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 518408908073837158511986170668280116089937279981068157033618311573198766828613828987622539245618583729693888314599075148458673218870687552352655325781301574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G029082E0AtanPositive.hi) = N3.frac (1671318604861) 1099511627776 := root129_rup_cert (1671318604861 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082E0AtanValue.lo = N3.frac (1671318604859) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082E0AtanValue.hi = N3.frac (1671318604861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1671318604859 : Int) * 1099511627776 = (1671318604859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082E0AtanPositive.lo) = q11EdgeS001G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1671318604861 : Int) * 1099511627776 = (1671318604861 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082E0AtanPositive.hi) = q11EdgeS001G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082E0 : EV := ⟨⟨((-122412586083 : Rat) / 1099511627776), ((-122412585795 : Rat) / 1099511627776)⟩, ⟨((1927222130343 : Rat) / 2199023255552), ((963611065291 : Rat) / 1099511627776)⟩, ⟨((1671318604859 : Rat) / 1099511627776), ((1671318604861 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082E0AtU_exact : edge q11EdgeS001G029082E0U q11EdgeS001G029082Y = q11EdgeS001G029082E0 := by
  refine q11Edge082_exact q11EdgeS001G029082E0U q11EdgeS001G029082Y q11EdgeS001G029082E0LogArgument q11EdgeS001G029082E0AtanArgument q11EdgeS001G029082E0LogValue q11EdgeS001G029082E0AtanValue q11EdgeS001G029082E0
    q11EdgeS001G029082E0LogArgument_exact q11EdgeS001G029082E0AtanArgument_exact q11EdgeS001G029082E0LogValue_exact q11EdgeS001G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082E0U = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (30074654939079212489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30074654939079212489 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082E0LogValue.lo = N3.frac (1927222130343) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082E0LogValue.hi = N3.frac (963611065291) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927222130343 : Int) * (2199023255552 : Int) = (1927222130343 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) = N3.frac (1927222130343) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (963611065291 : Int) * (1099511627776 : Int) = (963611065291 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) = N3.frac (963611065291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082E0AtanValue.lo = N3.frac (1671318604859) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082E0AtanValue.hi = N3.frac (1671318604861) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927222130343 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271801125209 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271801125209) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30074654939079212489 : Int) * (-271801125209 : Int) * (27566045776072129981563535360000 : Int) = (-8174325052714139300891805535201 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-8174325052714139300891805535201) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (852909832180449566261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1671318604859 : Int) * (852909832180449566261248 : Int) = (157960952376711037640625 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.lo) = N3.frac (157960952376711037640625) (852909832180449566261248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (852909832180449566261248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8174325052714139300891805535201 : Int) * 852909832180449566261248 + (157960952376711037640625 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (-3069027071898838564346805535201 : Int) * 27566045776072129981563535360000 * 852909832180449566261248 := rfl
  have hBridge57 : ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.lo)) = N3.frac (-3069027071898838564346805535201) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((963611065291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-135900562485 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-135900562485) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30074654939079212489 : Int) * (-135900562485 : Int) * (2756604577607212998156353536000 : Int) = (-817432504552629677045187375033 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-817432504552629677045187375033) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1671318604861 : Int) * (86143893050225406192386048 : Int) = (15954056190066906381421875 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.hi) = N3.frac (15954056190066906381421875) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756604577607212998156353536000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-817432504552629677045187375033 : Int) * 86143893050225406192386048 + (15954056190066906381421875 : Int) * 2756604577607212998156353536000) * (2756604577607212998156353536000 : Int) = (-306902706470488672839687375033 : Int) * 2756604577607212998156353536000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.hi)) = N3.frac (-306902706470488672839687375033) (2756604577607212998156353536000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-122412586083 : Int) * 27566045776072129981563535360000 ≤ (-3069027071898838564346805535201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19245175896512402995236017537024 rfl
  have hInt80 : (-3069027071898838564346805535201 : Int) * 1099511627776 < ((-122412586083 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8320869879559726986327517822975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.lo))) = N3.frac (-122412586083) 1099511627776 := root129_rdn_cert (-122412586083 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756604577607212998156353536000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-122412585795 : Int)-1) * 2756604577607212998156353536000 < (-306902706470488672839687375033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1762373145126431030617562939391 rfl
  have hInt84 : (-306902706470488672839687375033 : Int) * 1099511627776 ≤ (-122412585795 : Int) * 2756604577607212998156353536000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 994231432480781967538790596608 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.hi))) = N3.frac (-122412585795) 1099511627776 := root129_rup_cert (-122412585795 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082E0.g.lo = N3.frac (-122412586083) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-122412586083 : Int) * 1099511627776 = (-122412586083 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.lo))) = q11EdgeS001G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082E0.g.hi = N3.frac (-122412585795) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-122412585795 : Int) * 1099511627776 = (-122412585795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082E0AtanValue.hi))) = q11EdgeS001G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082E0.l.lo = N3.frac (1927222130343) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927222130343 : Int) * 2199023255552 = (1927222130343 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.lo) = q11EdgeS001G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082E0.l.hi = N3.frac (963611065291) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (963611065291 : Int) * 1099511627776 = (963611065291 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082E0LogValue.hi) = q11EdgeS001G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082E0.a.lo = N3.frac (1671318604859) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1671318604859 : Int) * 1099511627776 = (1671318604859 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082E0AtanValue.lo = q11EdgeS001G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082E0.a.hi = N3.frac (1671318604861) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1671318604861 : Int) * 1099511627776 = (1671318604861 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082E0AtanValue.hi = q11EdgeS001G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082E0_exact : edge (q11EdgeS001G029082X) q11EdgeS001G029082Y = q11EdgeS001G029082E0 := by
  rw [q11EdgeS001G029082E0U_exact]
  exact q11EdgeS001G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
