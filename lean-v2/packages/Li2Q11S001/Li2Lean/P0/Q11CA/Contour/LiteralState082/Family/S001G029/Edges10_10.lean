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
def q11EdgeS001G029082F01U : Rat := ((48878034375704919989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082F01LogArgument : Rat := ((2391394970295999120039680155940891760121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082F01AtanArgument : Rat := ((48878034375704919989 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082F01U_exact : q11EdgeS001G029082X + frequencyEdge 1 = q11EdgeS001G029082F01U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 2 + (3 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (48878034375704919989 : Int) * 12535586291083805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G029082X + frequencyEdge 1) = N3.frac (48878034375704919989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082F01U = N3.frac (48878034375704919989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48878034375704919989 : Int) * 12535586291083805000 = (48878034375704919989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X + frequencyEdge 1) = q11EdgeS001G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082F01LogArgument_exact : q11EdgeS001G029082F01U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082F01LogArgument := by
  have hBridge1 : q11EdgeS001G029082F01U = N3.frac (48878034375704919989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48878034375704919989 : Int) * (48878034375704919989 : Int) * (157140923661208226299241533278025000000 : Int) = (2389062244432591847533430155940891760121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082F01U * q11EdgeS001G029082F01U) = N3.frac (2389062244432591847533430155940891760121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01U ^ 2) = (q11EdgeS001G029082F01U * q11EdgeS001G029082F01U) := pow_two q11EdgeS001G029082F01U
  have hBridge8 : (q11EdgeS001G029082F01U ^ 2) = N3.frac (2389062244432591847533430155940891760121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2389062244432591847533430155940891760121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082F01U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082F01LogArgument = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 = (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082F01U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082F01AtanArgument_exact : q11EdgeS001G029082F01U / q11EdgeS001G029082Y = q11EdgeS001G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G029082F01U = N3.frac (48878034375704919989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (48878034375704919989 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (48878034375704919989 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082F01U / q11EdgeS001G029082Y) = N3.frac (48878034375704919989) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082F01AtanArgument = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48878034375704919989 : Int) * 1527326377500000000 = (48878034375704919989 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082F01U / q11EdgeS001G029082Y) = q11EdgeS001G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082F01LogK : Int := 4
def q11EdgeS001G029082F01LogDown : Rat := ((1045783664745 : Rat) / 1099511627776)
def q11EdgeS001G029082F01LogUp : Rat := ((522891832373 : Rat) / 549755813888)
def q11EdgeS001G029082F01LogY : Rat := ((-53727963031 : Rat) / 2145295292521)
theorem q11EdgeS001G029082F01LogK_exact : logRed q11EdgeS001G029082F01LogArgument = q11EdgeS001G029082F01LogK := by
  have hBridge1 : q11EdgeS001G029082F01LogArgument = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (53374893388541512223989848656895086281 : Int) * 2391394970295999120039680155940891760121 + (-812267413322788321664809678303363282650 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082F01LogArgument.num = (2391394970295999120039680155940891760121 : Int) ∧ q11EdgeS001G029082F01LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (53374893388541512223989848656895086281) (-812267413322788321664809678303363282650) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2391394970295999120039680155940891760121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2391394970295999120039680155940891760121 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2391394970295999120039680155940891760121 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2514254778579331620787864532448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2391394970295999120039680155940891760121 : Int) * 1 * (2514254778579331620787864532448400000000 : Int) = (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082F01LogArgument / pow2z (4 : Int)) = N3.frac (2391394970295999120039680155940891760121) (2514254778579331620787864532448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2514254778579331620787864532448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2514254778579331620787864532448399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2391394970295999120039680155940891760121 : Int) * 3 ≤ (4 : Int) * 2514254778579331620787864532448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2882834203429329123032417661970924719637 rfl
  have hBridge42 : (q11EdgeS001G029082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2514254778579331620787864532448400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2514254778579331620787864532448399999999 rfl
  have hInt45 : (2 : Int) * 2514254778579331620787864532448400000000 ≤ (2391394970295999120039680155940891760121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2145675353729334118543311402925875280363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (130 : Int) - 126 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2391394970295999120039680155940891760121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G029082F01LogDown_exact : rdn (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK) = q11EdgeS001G029082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogArgument = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2514254778579331620787864532448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2391394970295999120039680155940891760121 : Int) * 1 * (2514254778579331620787864532448400000000 : Int) = (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK) = N3.frac (2391394970295999120039680155940891760121) (2514254778579331620787864532448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2514254778579331620787864532448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1045783664745 : Int) * 2514254778579331620787864532448400000000 ≤ (2391394970295999120039680155940891760121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171213914898755002481696400008432720896 rfl
  have hInt18 : (2391394970295999120039680155940891760121 : Int) * 1099511627776 < ((1045783664745 : Int)+1) * 2514254778579331620787864532448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2343040863680576618306168132439967279103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK)) = N3.frac (1045783664745) 1099511627776 := root129_rdn_cert (1045783664745 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F01LogDown = N3.frac (1045783664745) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045783664745 : Int) * 1099511627776 = (1045783664745 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK)) = q11EdgeS001G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F01LogUp_exact : rup (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK) = q11EdgeS001G029082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogArgument = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2514254778579331620787864532448400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2391394970295999120039680155940891760121 : Int) * 1 * (2514254778579331620787864532448400000000 : Int) = (2391394970295999120039680155940891760121 : Int) * 157140923661208226299241533278025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK) = N3.frac (2391394970295999120039680155940891760121) (2514254778579331620787864532448400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2514254778579331620787864532448400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1045783664746 : Int)-1) * 2514254778579331620787864532448400000000 < (2391394970295999120039680155940891760121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171213914898755002481696400008432720895 rfl
  have hInt18 : (2391394970295999120039680155940891760121 : Int) * 1099511627776 ≤ (1045783664746 : Int) * 2514254778579331620787864532448400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343040863680576618306168132439967279104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK)) = N3.frac (1045783664746) 1099511627776 := root129_rup_cert (1045783664746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F01LogUp = N3.frac (522891832373) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1045783664746 : Int) * 549755813888 = (522891832373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082F01LogArgument / pow2z q11EdgeS001G029082F01LogK)) = q11EdgeS001G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F01LogY_exact : logCoordinate q11EdgeS001G029082F01LogDown = q11EdgeS001G029082F01LogY := by
  have hBridge1 : q11EdgeS001G029082F01LogDown = N3.frac (1045783664745) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1045783664745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53727963031 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082F01LogDown - (1 : Rat)) = N3.frac (-53727963031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1045783664745 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145295292521 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082F01LogDown + (1 : Rat)) = N3.frac (2145295292521) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53727963031 : Int) * 1099511627776 * (2145295292521 : Int) = (-53727963031 : Int) * 1099511627776 * (2145295292521 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082F01LogDown - (1 : Rat)) / (q11EdgeS001G029082F01LogDown + (1 : Rat))) = N3.frac (-53727963031) (2145295292521) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082F01LogDown = ((q11EdgeS001G029082F01LogDown - (1 : Rat)) / (q11EdgeS001G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082F01LogDown = N3.frac (-53727963031) (2145295292521) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt23 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53727963031 : Int) * 2145295292521 = (-53727963031 : Int) * 2145295292521 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082F01LogDown = q11EdgeS001G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082F01LogH0 : Rat := ((7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828 : Rat) / 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465)
def q11EdgeS001G029082F01LogH1 : Rat := ((518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683 : Rat) / 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865)
def q11EdgeS001G029082F01LogH2 : Rat := ((67585003055243722683666404603535657425747224811589911294976423113572182583648 : Rat) / 337773611677109016776756755460287122183295912497397435617424386616883311934265)
def q11EdgeS001G029082F01LogH3 : Rat := ((2097951476789811141807286862597915986595736642951119 : Rat) / 14678495827523364904163642771175541843289027573685333)
def q11EdgeS001G029082F01LogH4 : Rat := ((50651191059343537068252500 : Rat) / 455626897319163532895008659)
def q11EdgeS001G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F01LogP1 : Rat := ((2886694011460502706961 : Rat) / 4602291892112762958535441)
def q11EdgeS001G029082F01LogP2 : Rat := ((8333002315801928933679276164260408637855521 : Rat) / 21181090660206875763583900102706409586275653064481)
def q11EdgeS001G029082F01LogP3 : Rat := ((24054827882511929038638652757650228774339203414237225158518981681 : Rat) / 97481561811575473817245816871655735117834318181067080986269664247296771121)
def q11EdgeS001G029082F01LogP4 : Rat := ((69438927595160310547272869503284591792888886830593486384635925640872655884801670181441 : Rat) / 448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361)
def q11EdgeS001G029082F01LogP5 : Rat := ((200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801 : Rat) / 2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201)
def q11EdgeS001G029082F01LogP6 : Rat := ((578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761 : Rat) / 9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641)
theorem q11EdgeS001G029082F01LogH6_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 6 0 = q11EdgeS001G029082F01LogH6 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082F01LogH5_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 5 1 = q11EdgeS001G029082F01LogH5 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4602291892112762958535441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH6)) = q11EdgeS001G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 5 0 q11EdgeS001G029082F01LogH6 q11EdgeS001G029082F01LogH5 q11EdgeS001G029082F01LogH6_exact hBridge32
theorem q11EdgeS001G029082F01LogH4_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 4 2 = q11EdgeS001G029082F01LogH4 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH4 = N3.frac (50651191059343537068252500) (455626897319163532895008659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50625210813240392543889851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (1 : Int) * (50625210813240392543889851 : Int) = (2886694011460502706961 : Int) * 4602291892112762958535441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH5) = N3.frac (2886694011460502706961) (50625210813240392543889851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50625210813240392543889851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455626897319163532895008659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50625210813240392543889851 + (2886694011460502706961 : Int) * 9) * (455626897319163532895008659 : Int) = (50651191059343537068252500 : Int) * 9 * 50625210813240392543889851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH5)) = N3.frac (50651191059343537068252500) (455626897319163532895008659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455626897319163532895008659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455626897319163532895008659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50651191059343537068252500 : Int) * 455626897319163532895008659 = (50651191059343537068252500 : Int) * 455626897319163532895008659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH5)) = q11EdgeS001G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 4 1 q11EdgeS001G029082F01LogH5 q11EdgeS001G029082F01LogH4 q11EdgeS001G029082F01LogH5_exact hBridge32
theorem q11EdgeS001G029082F01LogH3_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 3 3 = q11EdgeS001G029082F01LogH3 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH3 = N3.frac (2097951476789811141807286862597915986595736642951119) (14678495827523364904163642771175541843289027573685333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH4 = N3.frac (50651191059343537068252500) (455626897319163532895008659) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455626897319163532895008659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2096927975360480700594806110167934549041289653383619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (50651191059343537068252500 : Int) * (2096927975360480700594806110167934549041289653383619 : Int) = (146214489904348744640107489997348222063855652500 : Int) * 4602291892112762958535441 * 455626897319163532895008659 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH4) = N3.frac (146214489904348744640107489997348222063855652500) (2096927975360480700594806110167934549041289653383619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2096927975360480700594806110167934549041289653383619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14678495827523364904163642771175541843289027573685333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2096927975360480700594806110167934549041289653383619 + (146214489904348744640107489997348222063855652500 : Int) * 7) * (14678495827523364904163642771175541843289027573685333 : Int) = (2097951476789811141807286862597915986595736642951119 : Int) * 7 * 2096927975360480700594806110167934549041289653383619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH4)) = N3.frac (2097951476789811141807286862597915986595736642951119) (14678495827523364904163642771175541843289027573685333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14678495827523364904163642771175541843289027573685333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14678495827523364904163642771175541843289027573685333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2097951476789811141807286862597915986595736642951119 : Int) * 14678495827523364904163642771175541843289027573685333 = (2097951476789811141807286862597915986595736642951119 : Int) * 14678495827523364904163642771175541843289027573685333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH4)) = q11EdgeS001G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 3 2 q11EdgeS001G029082F01LogH4 q11EdgeS001G029082F01LogH3 q11EdgeS001G029082F01LogH4_exact hBridge32
theorem q11EdgeS001G029082F01LogH2_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 2 4 = q11EdgeS001G029082F01LogH2 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH2 = N3.frac (67585003055243722683666404603535657425747224811589911294976423113572182583648) (337773611677109016776756755460287122183295912497397435617424386616883311934265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH3 = N3.frac (2097951476789811141807286862597915986595736642951119) (14678495827523364904163642771175541843289027573685333) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14678495827523364904163642771175541843289027573685333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67554722335421803355351351092057424436659182499479487123484877323376662386853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (2097951476789811141807286862597915986595736642951119 : Int) * (67554722335421803355351351092057424436659182499479487123484877323376662386853 : Int) = (6056143964383865663010702295646597817608462422084834298309158039104039359 : Int) * 4602291892112762958535441 * 14678495827523364904163642771175541843289027573685333 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH3) = N3.frac (6056143964383865663010702295646597817608462422084834298309158039104039359) (67554722335421803355351351092057424436659182499479487123484877323376662386853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67554722335421803355351351092057424436659182499479487123484877323376662386853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337773611677109016776756755460287122183295912497397435617424386616883311934265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67554722335421803355351351092057424436659182499479487123484877323376662386853 + (6056143964383865663010702295646597817608462422084834298309158039104039359 : Int) * 5) * (337773611677109016776756755460287122183295912497397435617424386616883311934265 : Int) = (67585003055243722683666404603535657425747224811589911294976423113572182583648 : Int) * 5 * 67554722335421803355351351092057424436659182499479487123484877323376662386853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH3)) = N3.frac (67585003055243722683666404603535657425747224811589911294976423113572182583648) (337773611677109016776756755460287122183295912497397435617424386616883311934265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337773611677109016776756755460287122183295912497397435617424386616883311934265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337773611677109016776756755460287122183295912497397435617424386616883311934265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67585003055243722683666404603535657425747224811589911294976423113572182583648 : Int) * 337773611677109016776756755460287122183295912497397435617424386616883311934265 = (67585003055243722683666404603535657425747224811589911294976423113572182583648 : Int) * 337773611677109016776756755460287122183295912497397435617424386616883311934265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH3)) = q11EdgeS001G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 2 3 q11EdgeS001G029082F01LogH3 q11EdgeS001G029082F01LogH2 q11EdgeS001G029082F01LogH3_exact hBridge32
theorem q11EdgeS001G029082F01LogH1_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 1 5 = q11EdgeS001G029082F01LogH1 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH1 = N3.frac (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683) (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH2 = N3.frac (67585003055243722683666404603535657425747224811589911294976423113572182583648) (337773611677109016776756755460287122183295912497397435617424386616883311934265) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337773611677109016776756755460287122183295912497397435617424386616883311934265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (67585003055243722683666404603535657425747224811589911294976423113572182583648 : Int) * (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) = (195097223584111833273191847412360390536074633299530558207100272345725304084888466150366842814373728 : Int) * 4602291892112762958535441 * 337773611677109016776756755460287122183295912497397435617424386616883311934265 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH2) = N3.frac (195097223584111833273191847412360390536074633299530558207100272345725304084888466150366842814373728) (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 + (195097223584111833273191847412360390536074633299530558207100272345725304084888466150366842814373728 : Int) * 3) * (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) = (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683 : Int) * 3 * 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH2)) = N3.frac (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683) (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683 : Int) * 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 = (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683 : Int) * 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH2)) = q11EdgeS001G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 1 4 q11EdgeS001G029082F01LogH2 q11EdgeS001G029082F01LogH1 q11EdgeS001G029082F01LogH2_exact hBridge32
theorem q11EdgeS001G029082F01LogH0_exact : hsum (q11EdgeS001G029082F01LogY ^ 2) 0 6 = q11EdgeS001G029082F01LogH0 := by
  have hBridge1 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt2 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge6 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge8 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F01LogH0 = N3.frac (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828) (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F01LogH1 = N3.frac (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683) (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865) := rfl
  have hInt19 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2886694011460502706961 : Int) * (518372682020652012393163719761188292677317460383506580996582472697448954412704672622302046969902635683 : Int) * (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) = (1496383316893735565775587434190348607475810685678724835132475693149581141448428719836684571733082034648242525939630091089363 : Int) * 4602291892112762958535441 * 1554532754391203701679671583741327796860344157250621151315126117275309687325859352468455040381264785865 := rfl
  have hBridge23 : ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH1) = N3.frac (1496383316893735565775587434190348607475810685678724835132475693149581141448428719836684571733082034648242525939630091089363) (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 + (1496383316893735565775587434190348607475810685678724835132475693149581141448428719836684571733082034648242525939630091089363 : Int) * 1) * (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) = (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828 : Int) * 1 * 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH1)) = N3.frac (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828) (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828 : Int) * 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 = (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828 : Int) * 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F01LogY ^ 2) * q11EdgeS001G029082F01LogH1)) = q11EdgeS001G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 0 5 q11EdgeS001G029082F01LogH1 q11EdgeS001G029082F01LogH0 q11EdgeS001G029082F01LogH1_exact hBridge32
theorem q11EdgeS001G029082F01LogP0_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F01LogP0 := by
  have hBridge1 : q11EdgeS001G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082F01LogP1_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F01LogP1 := by
  have hBridge1 : q11EdgeS001G029082F01LogP1 = N3.frac (2886694011460502706961) (4602291892112762958535441) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2886694011460502706961 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 1 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP0 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2886694011460502706961 : Int) * 4602291892112762958535441 = (2886694011460502706961 : Int) * 4602291892112762958535441 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP0 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 0 q11EdgeS001G029082F01LogP0 q11EdgeS001G029082F01LogP1 q11EdgeS001G029082F01LogP0_exact hBridge19
theorem q11EdgeS001G029082F01LogP2_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F01LogP2 := by
  have hBridge1 : q11EdgeS001G029082F01LogP2 = N3.frac (8333002315801928933679276164260408637855521) (21181090660206875763583900102706409586275653064481) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP1 = N3.frac (2886694011460502706961) (4602291892112762958535441) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21181090660206875763583900102706409586275653064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2886694011460502706961 : Int) * (2886694011460502706961 : Int) * (21181090660206875763583900102706409586275653064481 : Int) = (8333002315801928933679276164260408637855521 : Int) * 4602291892112762958535441 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP1 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (8333002315801928933679276164260408637855521) (21181090660206875763583900102706409586275653064481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21181090660206875763583900102706409586275653064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21181090660206875763583900102706409586275653064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8333002315801928933679276164260408637855521 : Int) * 21181090660206875763583900102706409586275653064481 = (8333002315801928933679276164260408637855521 : Int) * 21181090660206875763583900102706409586275653064481 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP1 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 1 q11EdgeS001G029082F01LogP1 q11EdgeS001G029082F01LogP2 q11EdgeS001G029082F01LogP1_exact hBridge19
theorem q11EdgeS001G029082F01LogP3_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F01LogP3 := by
  have hBridge1 : q11EdgeS001G029082F01LogP3 = N3.frac (24054827882511929038638652757650228774339203414237225158518981681) (97481561811575473817245816871655735117834318181067080986269664247296771121) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP2 = N3.frac (8333002315801928933679276164260408637855521) (21181090660206875763583900102706409586275653064481) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (21181090660206875763583900102706409586275653064481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97481561811575473817245816871655735117834318181067080986269664247296771121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8333002315801928933679276164260408637855521 : Int) * (2886694011460502706961 : Int) * (97481561811575473817245816871655735117834318181067080986269664247296771121 : Int) = (24054827882511929038638652757650228774339203414237225158518981681 : Int) * 21181090660206875763583900102706409586275653064481 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP2 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (24054827882511929038638652757650228774339203414237225158518981681) (97481561811575473817245816871655735117834318181067080986269664247296771121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97481561811575473817245816871655735117834318181067080986269664247296771121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97481561811575473817245816871655735117834318181067080986269664247296771121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24054827882511929038638652757650228774339203414237225158518981681 : Int) * 97481561811575473817245816871655735117834318181067080986269664247296771121 = (24054827882511929038638652757650228774339203414237225158518981681 : Int) * 97481561811575473817245816871655735117834318181067080986269664247296771121 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP2 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 2 q11EdgeS001G029082F01LogP2 q11EdgeS001G029082F01LogP3 q11EdgeS001G029082F01LogP2_exact hBridge19
theorem q11EdgeS001G029082F01LogP4_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F01LogP4 := by
  have hBridge1 : q11EdgeS001G029082F01LogP4 = N3.frac (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441) (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP3 = N3.frac (24054827882511929038638652757650228774339203414237225158518981681) (97481561811575473817245816871655735117834318181067080986269664247296771121) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (97481561811575473817245816871655735117834318181067080986269664247296771121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24054827882511929038638652757650228774339203414237225158518981681 : Int) * (2886694011460502706961 : Int) * (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 : Int) = (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441 : Int) * 97481561811575473817245816871655735117834318181067080986269664247296771121 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP3 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441) (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441 : Int) * 448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 = (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441 : Int) * 448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP3 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 3 q11EdgeS001G029082F01LogP3 q11EdgeS001G029082F01LogP4 q11EdgeS001G029082F01LogP3_exact hBridge19
theorem q11EdgeS001G029082F01LogP5_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F01LogP5 := by
  have hBridge1 : q11EdgeS001G029082F01LogP5 = N3.frac (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801) (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP4 = N3.frac (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441) (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69438927595160310547272869503284591792888886830593486384635925640872655884801670181441 : Int) * (2886694011460502706961 : Int) * (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 : Int) = (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801 : Int) * 448638601555902944207697426765173967347862671645200909470454867900522276284519293641689766343799361 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP4 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801) (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801 : Int) * 2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 = (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801 : Int) * 2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP4 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 4 q11EdgeS001G029082F01LogP4 q11EdgeS001G029082F01LogP5 q11EdgeS001G029082F01LogP4_exact hBridge19
theorem q11EdgeS001G029082F01LogP6_exact : (q11EdgeS001G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F01LogP6 := by
  have hBridge1 : q11EdgeS001G029082F01LogP6 = N3.frac (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761) (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641) := rfl
  have hBridge2 : q11EdgeS001G029082F01LogP5 = N3.frac (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801) (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201) := rfl
  have hBridge3 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hInt4 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge8 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge10 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge9.trans hBridge8
  have hInt11 : (2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200448936451188715167752929707684731719688760003718205377920853273247773554392654012799633747018496523710801 : Int) * (2886694011460502706961 : Int) * (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 : Int) = (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761 : Int) * 2064765798429540520890660750996087094455084223069478370450102969915061459387358996786975158118609108883136683085760111653201 * 4602291892112762958535441 := rfl
  have hBridge15 : (q11EdgeS001G029082F01LogP5 * (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761) (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761 : Int) * 9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 = (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761 : Int) * 9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 := rfl
  have hBridge19 : (q11EdgeS001G029082F01LogP5 * (q11EdgeS001G029082F01LogY ^ 2)) = q11EdgeS001G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01LogY ^ 2) 5 q11EdgeS001G029082F01LogP5 q11EdgeS001G029082F01LogP6 q11EdgeS001G029082F01LogP5_exact hBridge19
def q11EdgeS001G029082F01LogPositive : QI := ⟨((2993408464335 : Rat) / 1099511627776), ((2993408464337 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F01LogPositive_exact : logPos q11EdgeS001G029082F01LogArgument q11EdgeS001G029082F01LogK = q11EdgeS001G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082F01LogArgument q11EdgeS001G029082F01LogK q11EdgeS001G029082F01LogDown q11EdgeS001G029082F01LogUp q11EdgeS001G029082F01LogY q11EdgeS001G029082F01LogH0 q11EdgeS001G029082F01LogP6 q11EdgeS001G029082F01LogPositive
    q11EdgeS001G029082F01LogDown_exact q11EdgeS001G029082F01LogUp_exact q11EdgeS001G029082F01LogY_exact q11EdgeS001G029082F01LogH0_exact q11EdgeS001G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01LogDown = N3.frac (1045783664745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F01LogUp = N3.frac (522891832373) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082F01LogY = N3.frac (-53727963031) (2145295292521) := rfl
  have hBridge7 : q11EdgeS001G029082F01LogH0 = N3.frac (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828) (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465) := rfl
  have hBridge8 : q11EdgeS001G029082F01LogP6 = N3.frac (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761) (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1045783664745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1045783664744 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145295292521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145295292520 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53727963031 : Int) * 1 < (0 : Int) * 2145295292521 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53727963030 rfl
  have hBridge16 : q11EdgeS001G029082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082F01LogY) = N3.frac (53727963031) (2145295292521) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53727963031) (2145295292521))
  have hInt18 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53727963031 : Int) * (7155909874875251640451915089635632130894342643621421278444739266448837537918647352586705607452713644314716849418098416969430828 : Int) * (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) = (-384472461210465355875022598069094294389006994523538530407955708484197201890218145645304541099299796762370390214768385609253202583895719668 : Int) * 2145295292521 * 7154413491558357904886139502201441782286866832935742553609606790755687956777198923866868922880980562280068606892158786878341465 := rfl
  have hBridge22 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0) = N3.frac (-384472461210465355875022598069094294389006994523538530407955708484197201890218145645304541099299796762370390214768385609253202583895719668) (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-384472461210465355875022598069094294389006994523538530407955708484197201890218145645304541099299796762370390214768385609253202583895719668 : Int) * (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) = (-768944922420930711750045196138188588778013989047077060815911416968394403780436291290609082198599593524740780429536771218506405167791439336 : Int) * 1 * 15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) = N3.frac (-768944922420930711750045196138188588778013989047077060815911416968394403780436291290609082198599593524740780429536771218506405167791439336) (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20386000808885114066092677205429621860514798490398772057698980038488659850219576026272936847383641366118508113973218845070882209054625639531194535104203564021961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53727963031 : Int) * (578634744457273335748763110695883319077394447687635415838229820777463595392890954207007985825699113503831673854818003181213585761 : Int) * (20386000808885114066092677205429621860514798490398772057698980038488659850219576026272936847383641366118508113973218845070882209054625639531194535104203564021961 : Int) = (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 2145295292521 * 9502654893224009772694251600425325865439508788380256222066452261058725253664510521432555712576131379430791975694960051091096144742839694872259596641 := rfl
  have hBridge32 : ((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) = N3.frac (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591) (20386000808885114066092677205429621860514798490398772057698980038488659850219576026272936847383641366118508113973218845070882209054625639531194535104203564021961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145295292521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53727963031 : Int) * (-53727963031 : Int) * (4602291892112762958535441 : Int) = (2886694011460502706961 : Int) * 2145295292521 * 2145295292521 := rfl
  have hBridge37 : (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) = N3.frac (2886694011460502706961) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082F01LogY ^ 2) = (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogY) := pow_two q11EdgeS001G029082F01LogY
  have hBridge39 : (q11EdgeS001G029082F01LogY ^ 2) = N3.frac (2886694011460502706961) (4602291892112762958535441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4602291892112762958535441 - (2886694011460502706961 : Int) * 1) * (4602291892112762958535441 : Int) = (4599405198101302455828480 : Int) * 1 * 4602291892112762958535441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2)) = N3.frac (4599405198101302455828480) (4602291892112762958535441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20386000808885114066092677205429621860514798490398772057698980038488659850219576026272936847383641366118508113973218845070882209054625639531194535104203564021961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4602291892112762958535441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20373214104383930776893172765985293111462478185047579548405970004820424975085500241237506470746934102454750768540405124771142428801091142142996223243497588654080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4599405198101302455828480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 4602291892112762958535441 * (20373214104383930776893172765985293111462478185047579548405970004820424975085500241237506470746934102454750768540405124771142428801091142142996223243497588654080 : Int) = (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 20386000808885114066092677205429621860514798490398772057698980038488659850219576026272936847383641366118508113973218845070882209054625639531194535104203564021961 * (4599405198101302455828480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))) = N3.frac (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591) (20373214104383930776893172765985293111462478185047579548405970004820424975085500241237506470746934102454750768540405124771142428801091142142996223243497588654080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20373214104383930776893172765985293111462478185047579548405970004820424975085500241237506470746934102454750768540405124771142428801091142142996223243497588654080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * (10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 : Int) = (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 1 * 20373214104383930776893172765985293111462478185047579548405970004820424975085500241237506470746934102454750768540405124771142428801091142142996223243497588654080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2)))) = N3.frac (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591) (10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G029082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G029082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522891832373 : Int) * 1099511627776 - (1045783664745 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1045783664745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1045783664745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1045783664745 : Int) = (1 : Int) * 1099511627776 * (1045783664745 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) / q11EdgeS001G029082F01LogDown) = N3.frac (1) (1045783664745) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-768944922420930711750045196138188588778013989047077060815911416968394403780436291290609082198599593524740780429536771218506405167791439336 : Int) * 10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 - (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265) * (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) = (-117889642441214382295817456938161521464985454362754658611741844412359237102657483508781757330347859817207610602408240876529312613568465118175795281514739221070497 : Int) * 15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 * 10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) = N3.frac (-117889642441214382295817456938161521464985454362754658611741844412359237102657483508781757330347859817207610602408240876529312613568465118175795281514739221070497) (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-117889642441214382295817456938161521464985454362754658611741844412359237102657483508781757330347859817207610602408240876529312613568465118175795281514739221070497 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240) * (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Int) = (610952963874109690832283582959336722135136006191305984943232571763051514271378824951100888344393795944074500077869020044713490450018234571119175188089657389091846179318449301807 : Int) * 2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogK : Rat) * L2.lo)) = N3.frac (610952963874109690832283582959336722135136006191305984943232571763051514271378824951100888344393795944074500077869020044713490450018234571119175188089657389091846179318449301807) (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-768944922420930711750045196138188588778013989047077060815911416968394403780436291290609082198599593524740780429536771218506405167791439336 : Int) * 10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 + (31088866158652513942171595115444979651279825913165939057962723687213319731217587107848438983564933980063341049718510936153483929481956001591 : Int) * 15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265) * (470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248 : Int) = (-23577928488242876456290880154572812004740435483883815602570112968095314651575741033057840722905066914676326358400248275548009809719702613134577141218815109667091 : Int) * 15348329584188876385705123338573655371799055578699456658742268924610011633878937769799980974372317385423934840750662741397352049596498683265 * 10186607052191965388446586382992646555731239092523789774202985002410212487542750120618753235373467051227375384270202562385571214400545571071498111621748794327040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) = N3.frac (-23577928488242876456290880154572812004740435483883815602570112968095314651575741033057840722905066914676326358400248275548009809719702613134577141218815109667091) (470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1045783664745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23577928488242876456290880154572812004740435483883815602570112968095314651575741033057840722905066914676326358400248275548009809719702613134577141218815109667091 : Int) * 1045783664745 + (1 : Int) * 470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248) * (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) = (-117889642438964293368820527611866848319763781767696781201528520405284510025058239176282199852366056672706173494891804714728752978125900119957155552597150108286303 : Int) * 470621245811268800946232290894260270874783246074599087568177907111351816924475055572586399474254177766704742753283358382213390105305205383503212756924794297909248 * 1045783664745 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) / q11EdgeS001G029082F01LogDown)) = N3.frac (-117889642438964293368820527611866848319763781767696781201528520405284510025058239176282199852366056672706173494891804714728752978125900119957155552597150108286303) (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-117889642438964293368820527611866848319763781767696781201528520405284510025058239176282199852366056672706173494891804714728752978125900119957155552597150108286303 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240) * (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Int) = (610952963874324276035111928662702052751528744382237599135023056089277434836885073661230301359422873879861049178458917173499067698640006590110922808769864948720738911475059398353 : Int) * 2353106229056344004731161454471301354373916230372995437840889535556759084622375277862931997371270888833523713766416791911066950526526026917516063784623971489546240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) / q11EdgeS001G029082F01LogDown)) + ((q11EdgeS001G029082F01LogK : Rat) * L2.hi)) = N3.frac (610952963874324276035111928662702052751528744382237599135023056089277434836885073661230301359422873879861049178458917173499067698640006590110922808769864948720738911475059398353) (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993408464335 : Int) * 224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 ≤ (610952963874109690832283582959336722135136006191305984943232571763051514271378824951100888344393795944074500077869020044713490450018234571119175188089657389091846179318449301807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79940492051231764664801947828955118195839697588497583593885640567655177505709486576521236205694380201305769841563196415383246804137987910865797221928611951434578097945268191232 rfl
  have hInt115 : (610952963874109690832283582959336722135136006191305984943232571763051514271378824951100888344393795944074500077869020044713490450018234571119175188089657389091846179318449301807 : Int) * 1099511627776 < ((2993408464335 : Int)+1) * 224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144469205391427995307881143761096661968298736857169248170420383559995949796686837377386920892243288487804386576895436236047546054608161811950294676476841872565421902054731808767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogK : Rat) * L2.lo))) = N3.frac (2993408464335) 1099511627776 := root129_rdn_cert (2993408464335 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993408464337 : Int)-1) * 224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 < (610952963874324276035111928662702052751528744382237599135023056089277434836885073661230301359422873879861049178458917173499067698640006590110922808769864948720738911475059398353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91469720267009508112589163473292335648721865057608829305656144143854006977204446392634512256791315987542167314523310467868459100578250913119719556627588541444924309394243452927 rfl
  have hInt119 : (610952963874324276035111928662702052751528744382237599135023056089277434836885073661230301359422873879861049178458917173499067698640006590110922808769864948720738911475059398353 : Int) * 1099511627776 ≤ (2993408464337 : Int) * 224409697442659759972683091590051780164138434445666831764306024127651127302396323953908157097937668689110156418458632651430792858746149722816091898405453824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132939977175650251860093928116759444515416569388058002458649879983797120325191877561273644841146352701567989103935322183562333758167898809696372341777865282555075690605756547072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) / q11EdgeS001G029082F01LogDown)) + ((q11EdgeS001G029082F01LogK : Rat) * L2.hi))) = N3.frac (2993408464337) 1099511627776 := root129_rup_cert (2993408464337 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082F01LogPositive.lo = N3.frac (2993408464335) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G029082F01LogPositive.hi = N3.frac (2993408464337) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993408464335 : Int) * 1099511627776 = (2993408464335 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogK : Rat) * L2.lo))) = q11EdgeS001G029082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993408464337 : Int) * 1099511627776 = (2993408464337 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082F01LogY * q11EdgeS001G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082F01LogY) * q11EdgeS001G029082F01LogP6) / ((1 : Rat) - (q11EdgeS001G029082F01LogY ^ 2))))) + ((q11EdgeS001G029082F01LogUp - q11EdgeS001G029082F01LogDown) / q11EdgeS001G029082F01LogDown)) + ((q11EdgeS001G029082F01LogK : Rat) * L2.hi))) = q11EdgeS001G029082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082F01LogValue : QI := ⟨((2993408464335 : Rat) / 1099511627776), ((2993408464337 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F01LogValue_exact : logI q11EdgeS001G029082F01LogArgument = q11EdgeS001G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082F01LogArgument q11EdgeS001G029082F01LogK q11EdgeS001G029082F01LogPositive q11EdgeS001G029082F01LogValue q11EdgeS001G029082F01LogK_exact q11EdgeS001G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01LogArgument = N3.frac (2391394970295999120039680155940891760121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (2391394970295999120039680155940891760121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2391394970295999120039680155940891760120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F01LogPositive.lo = N3.frac (2993408464335) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082F01LogPositive.hi = N3.frac (2993408464337) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082F01LogValue.lo = N3.frac (2993408464335) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082F01LogValue.hi = N3.frac (2993408464337) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993408464335 : Int) * 1099511627776 = (2993408464335 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082F01LogPositive.lo = q11EdgeS001G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993408464337 : Int) * 1099511627776 = (2993408464337 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082F01LogPositive.hi = q11EdgeS001G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082F01AtanMagnitude : Rat := ((48878034375704919989 : Rat) / 1527326377500000000)
def q11EdgeS001G029082F01AtanReduced : Rat := ((1527326377500000000 : Rat) / 48878034375704919989)
def q11EdgeS001G029082F01AtanRatio : Rat := ((1527326377500000000 : Rat) / 48878034375704919989)
def q11EdgeS001G029082F01AtanDown : Rat := ((34357214501 : Rat) / 1099511627776)
def q11EdgeS001G029082F01AtanUp : Rat := ((17178607251 : Rat) / 549755813888)
def q11EdgeS001G029082F01AtanIndex : Nat := 0
theorem q11EdgeS001G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082F01AtanArgument = q11EdgeS001G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082F01AtanArgument = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (48878034375704919989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48878034375704919989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082F01AtanMagnitude = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48878034375704919989 : Int) * 1527326377500000000 = (48878034375704919989 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082F01AtanArgument = q11EdgeS001G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082F01AtanMagnitude = q11EdgeS001G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G029082F01AtanMagnitude = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (48878034375704919989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47350707998204919988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (48878034375704919989 : Int) = (1527326377500000000 : Int) * 1 * (48878034375704919989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082F01AtanMagnitude) = N3.frac (1527326377500000000) (48878034375704919989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082F01AtanReduced = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hInt14 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 48878034375704919989 = (1527326377500000000 : Int) * 48878034375704919989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082F01AtanMagnitude) = q11EdgeS001G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082F01AtanIndex_exact : atIdx q11EdgeS001G029082F01AtanReduced = q11EdgeS001G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G029082F01AtanReduced = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (48878034375704919989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48878034375704919988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 48878034375704919989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36659423355704919988 rfl
  have hBridge13 : q11EdgeS001G029082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082F01AtanIndex]
theorem q11EdgeS001G029082F01AtanRatio_exact : (q11EdgeS001G029082F01AtanReduced - (q11EdgeS001G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082F01AtanReduced * ((q11EdgeS001G029082F01AtanIndex : Rat) / 4)) = q11EdgeS001G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G029082F01AtanReduced = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 48878034375704919989) * (48878034375704919989 : Int) = (1527326377500000000 : Int) * 48878034375704919989 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082F01AtanReduced - ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (48878034375704919989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 48878034375704919989 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082F01AtanReduced * ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082F01AtanReduced * ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (48878034375704919989 : Int) = (1527326377500000000 : Int) * 48878034375704919989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F01AtanReduced - ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F01AtanReduced * ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (48878034375704919989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082F01AtanRatio = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hInt35 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (48878034375704919989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 48878034375704919989 = (1527326377500000000 : Int) * 48878034375704919989 := rfl
  have hBridge38 : ((q11EdgeS001G029082F01AtanReduced - ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F01AtanReduced * ((q11EdgeS001G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082F01AtanDown_exact : rdn q11EdgeS001G029082F01AtanRatio = q11EdgeS001G029082F01AtanDown := by
  have hBridge1 : q11EdgeS001G029082F01AtanRatio = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hInt2 : 0 < (48878034375704919989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34357214501 : Int) * 48878034375704919989 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36900902296884439511 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((34357214501 : Int)+1) * 48878034375704919989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11977132078820480477 rfl
  have hBridge5 : (rdn q11EdgeS001G029082F01AtanRatio) = N3.frac (34357214501) 1099511627776 := root129_rdn_cert (34357214501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34357214501 : Int) * 1099511627776 = (34357214501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082F01AtanRatio) = q11EdgeS001G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082F01AtanUp_exact : rup q11EdgeS001G029082F01AtanRatio = q11EdgeS001G029082F01AtanUp := by
  have hBridge1 : q11EdgeS001G029082F01AtanRatio = N3.frac (1527326377500000000) (48878034375704919989) := rfl
  have hInt2 : 0 < (48878034375704919989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34357214502 : Int)-1) * 48878034375704919989 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36900902296884439510 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (34357214502 : Int) * 48878034375704919989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11977132078820480478 rfl
  have hBridge5 : (rup q11EdgeS001G029082F01AtanRatio) = N3.frac (34357214502) 1099511627776 := root129_rup_cert (34357214502 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F01AtanUp = N3.frac (17178607251) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34357214502 : Int) * 549755813888 = (17178607251 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082F01AtanRatio) = q11EdgeS001G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082F01AtanH0 : Rat := ((8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G029082F01AtanH1 : Rat := ((2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G029082F01AtanH2 : Rat := ((1223571698264576778261995975093266289582663500956563990817682577231681554093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G029082F01AtanH3 : Rat := ((144578867951164690825049411149895475607919114125135 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G029082F01AtanH4 : Rat := ((13287560252066511399656927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F01AtanP1 : Rat := ((1180418188267724679001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082F01AtanP2 : Rat := ((1393387099193257505010160644122188490358001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082F01AtanP3 : Rat := ((1644779475185325399737144160716005996073903322724900601297037001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082F01AtanP4 : Rat := ((1941527608198200829569519874117527510686846333919783423612790188601255303345144716001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082F01AtanP5 : Rat := ((2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082F01AtanP6 : Rat := ((2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082F01AtanH6_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 6 0 = q11EdgeS001G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082F01AtanH5_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 5 1 = q11EdgeS001G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1180418188267724679001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH6)) = q11EdgeS001G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 5 0 q11EdgeS001G029082F01AtanH6 q11EdgeS001G029082F01AtanH5 q11EdgeS001G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3fb930a55120343d : q11EdgeS001G029082F01AtanH4 = N3.frac (13287560252066511399656927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanH4_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 4 2 = q11EdgeS001G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH4 = N3.frac (13287560252066511399656927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3fb930a55120343d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1180418188267724679001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1180418188267724679001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH5) = N3.frac (-1180418188267724679001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1180418188267724679001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287560252066511399656927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH5)) = N3.frac (13287560252066511399656927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287560252066511399656927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287560252066511399656927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH5)) = q11EdgeS001G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 4 1 q11EdgeS001G029082F01AtanH5 q11EdgeS001G029082F01AtanH4 q11EdgeS001G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2196a849889ce681 : q11EdgeS001G029082F01AtanH3 = N3.frac (144578867951164690825049411149895475607919114125135) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanH3_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 3 3 = q11EdgeS001G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH3 = N3.frac (144578867951164690825049411149895475607919114125135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2196a849889ce681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH4 = N3.frac (13287560252066511399656927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3fb930a55120343d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1180418188267724679001 : Int) * (13287560252066511399656927 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-15684877799242582445055327002363334002601089927 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH4) = N3.frac (-15684877799242582445055327002363334002601089927) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-15684877799242582445055327002363334002601089927 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144578867951164690825049411149895475607919114125135 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH4)) = N3.frac (144578867951164690825049411149895475607919114125135) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144578867951164690825049411149895475607919114125135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144578867951164690825049411149895475607919114125135 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH4)) = q11EdgeS001G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 3 2 q11EdgeS001G029082F01AtanH4 q11EdgeS001G029082F01AtanH3 q11EdgeS001G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1affa11b999858df : q11EdgeS001G029082F01AtanH2 = N3.frac (1223571698264576778261995975093266289582663500956563990817682577231681554093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanH2_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 2 4 = q11EdgeS001G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH2 = N3.frac (1223571698264576778261995975093266289582663500956563990817682577231681554093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1affa11b999858df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH3 = N3.frac (144578867951164690825049411149895475607919114125135) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2196a849889ce681
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1180418188267724679001 : Int) * (144578867951164690825049411149895475607919114125135 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-170663525368712427845838584315248377156567915647989432118104052820790135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH3) = N3.frac (-170663525368712427845838584315248377156567915647989432118104052820790135) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-170663525368712427845838584315248377156567915647989432118104052820790135 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223571698264576778261995975093266289582663500956563990817682577231681554093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH3)) = N3.frac (1223571698264576778261995975093266289582663500956563990817682577231681554093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223571698264576778261995975093266289582663500956563990817682577231681554093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223571698264576778261995975093266289582663500956563990817682577231681554093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH3)) = q11EdgeS001G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 2 3 q11EdgeS001G029082F01AtanH3 q11EdgeS001G029082F01AtanH2 q11EdgeS001G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ea258035385364bc : q11EdgeS001G029082F01AtanH1 = N3.frac (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanH1_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 1 5 = q11EdgeS001G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH1 = N3.frac (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea258035385364bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH2 = N3.frac (1223571698264576778261995975093266289582663500956563990817682577231681554093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1affa11b999858df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1180418188267724679001 : Int) * (1223571698264576778261995975093266289582663500956563990817682577231681554093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1444326287281134805335495324912198151660049634428016428795252457060571175779545378761001242701093 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH2) = N3.frac (-1444326287281134805335495324912198151660049634428016428795252457060571175779545378761001242701093) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1444326287281134805335495324912198151660049634428016428795252457060571175779545378761001242701093 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH2)) = N3.frac (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH2)) = q11EdgeS001G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 1 4 q11EdgeS001G029082F01AtanH2 q11EdgeS001G029082F01AtanH1 q11EdgeS001G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a7ede0817585e4ca : q11EdgeS001G029082F01AtanH0 = N3.frac (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanH0_exact : hsum (-q11EdgeS001G029082F01AtanDown ^ 2) 0 6 = q11EdgeS001G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge8 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (-1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F01AtanH0 = N3.frac (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7ede0817585e4ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F01AtanH1 = N3.frac (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea258035385364bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1180418188267724679001 : Int) * (2465620700201370010360914575300920494214463673687505932860037804577603212100860289897760209169044187 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2910463519887099933247404651083806023341922875379418596195258218750229168102340764995918151314649780019126127910560017187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH1) = N3.frac (-2910463519887099933247404651083806023341922875379418596195258218750229168102340764995918151314649780019126127910560017187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2910463519887099933247404651083806023341922875379418596195258218750229168102340764995918151314649780019126127910560017187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH1)) = N3.frac (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F01AtanDown ^ 2)) * q11EdgeS001G029082F01AtanH1)) = q11EdgeS001G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F01AtanDown ^ 2) 0 5 q11EdgeS001G029082F01AtanH1 q11EdgeS001G029082F01AtanH0 q11EdgeS001G029082F01AtanH1_exact hBridge33
theorem q11EdgeS001G029082F01AtanP0_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f34f45ddb5c11517 : q11EdgeS001G029082F01AtanP1 = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP1_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP1 = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f34f45ddb5c11517
  have hBridge2 : q11EdgeS001G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP0 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1180418188267724679001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1180418188267724679001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP0 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 0 q11EdgeS001G029082F01AtanP0 q11EdgeS001G029082F01AtanP1 q11EdgeS001G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_415a85e102bfe125 : q11EdgeS001G029082F01AtanP2 = N3.frac (1393387099193257505010160644122188490358001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP2_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP2 = N3.frac (1393387099193257505010160644122188490358001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_415a85e102bfe125
  have hBridge2 : q11EdgeS001G029082F01AtanP1 = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f34f45ddb5c11517
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1180418188267724679001 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1393387099193257505010160644122188490358001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP1 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (1393387099193257505010160644122188490358001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1393387099193257505010160644122188490358001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1393387099193257505010160644122188490358001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP1 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 1 q11EdgeS001G029082F01AtanP1 q11EdgeS001G029082F01AtanP2 q11EdgeS001G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_323eafb38e3c65cf : q11EdgeS001G029082F01AtanP3 = N3.frac (1644779475185325399737144160716005996073903322724900601297037001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP3_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP3 = N3.frac (1644779475185325399737144160716005996073903322724900601297037001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_323eafb38e3c65cf
  have hBridge2 : q11EdgeS001G029082F01AtanP2 = N3.frac (1393387099193257505010160644122188490358001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_415a85e102bfe125
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1393387099193257505010160644122188490358001 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1644779475185325399737144160716005996073903322724900601297037001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP2 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (1644779475185325399737144160716005996073903322724900601297037001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1644779475185325399737144160716005996073903322724900601297037001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1644779475185325399737144160716005996073903322724900601297037001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP2 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 2 q11EdgeS001G029082F01AtanP2 q11EdgeS001G029082F01AtanP3 q11EdgeS001G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1107c807b648ace : q11EdgeS001G029082F01AtanP4 = N3.frac (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP4_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP4 = N3.frac (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1107c807b648ace
  have hBridge2 : q11EdgeS001G029082F01AtanP3 = N3.frac (1644779475185325399737144160716005996073903322724900601297037001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_323eafb38e3c65cf
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1644779475185325399737144160716005996073903322724900601297037001 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP3 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP3 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 3 q11EdgeS001G029082F01AtanP3 q11EdgeS001G029082F01AtanP4 q11EdgeS001G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9f97ff3f1d3c4105 : q11EdgeS001G029082F01AtanP5 = N3.frac (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP5_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP5 = N3.frac (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f97ff3f1d3c4105
  have hBridge2 : q11EdgeS001G029082F01AtanP4 = N3.frac (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1107c807b648ace
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1941527608198200829569519874117527510686846333919783423612790188601255303345144716001 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP4 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP4 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 4 q11EdgeS001G029082F01AtanP4 q11EdgeS001G029082F01AtanP5 q11EdgeS001G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1a7e4015ee7e9e52 : q11EdgeS001G029082F01AtanP6 = N3.frac (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanP6_exact : (q11EdgeS001G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G029082F01AtanP6 = N3.frac (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a7e4015ee7e9e52
  have hBridge2 : q11EdgeS001G029082F01AtanP5 = N3.frac (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9f97ff3f1d3c4105
  have hBridge3 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34357214501 : Int) * (34357214501 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1180418188267724679001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F01AtanDown ^ 2) = (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanDown) := pow_two q11EdgeS001G029082F01AtanDown
  have hBridge10 : (q11EdgeS001G029082F01AtanDown ^ 2) = N3.frac (1180418188267724679001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2291814501741089023776992082918031540516922765866456218035133883223047096661299389533402776791259033395001 : Int) * (1180418188267724679001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F01AtanP5 * (q11EdgeS001G029082F01AtanDown ^ 2)) = N3.frac (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F01AtanP5 * (q11EdgeS001G029082F01AtanDown ^ 2)) = q11EdgeS001G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F01AtanDown ^ 2) 5 q11EdgeS001G029082F01AtanP5 q11EdgeS001G029082F01AtanP6 q11EdgeS001G029082F01AtanP5_exact hBridge19
def q11EdgeS001G029082F01AtanSeries : QI := ⟨((4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Rat) / (45045 * 2 ^ 520)), ((4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082F01AtanShifted : QI := ⟨((4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Rat) / (45045 * 2 ^ 520)), ((4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G029082F01AtanPositive : QI := ⟨((4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G029082F01AtanValue : QI := ⟨((423190696869 : Rat) / 274877906944), ((846381393739 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4ea0614a135cfbf5 : q11EdgeS001G029082F01AtanSeries.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b7a4b5af17f8b421 : q11EdgeS001G029082F01AtanSeries.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanSeries_exact : atser q11EdgeS001G029082F01AtanRatio = q11EdgeS001G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082F01AtanRatio q11EdgeS001G029082F01AtanDown q11EdgeS001G029082F01AtanUp q11EdgeS001G029082F01AtanH0 q11EdgeS001G029082F01AtanP6 q11EdgeS001G029082F01AtanSeries
    q11EdgeS001G029082F01AtanDown_exact q11EdgeS001G029082F01AtanUp_exact q11EdgeS001G029082F01AtanH0_exact q11EdgeS001G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01AtanDown = N3.frac (34357214501) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F01AtanUp = N3.frac (17178607251) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G029082F01AtanH0 = N3.frac (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7ede0817585e4ca
  have hBridge7 : q11EdgeS001G029082F01AtanP6 = N3.frac (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1a7e4015ee7e9e52
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34357214501 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34357214501 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34357214501 : Int) * (8944585364051251163224512526339352338529088649277880053362039412194593781120252398626725230964362936145385364757659504530653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (307311037975214010572330339688602540612259865551284483747908914295585613690509155734878156591431384483961171098285033479881026450599153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) = N3.frac (307311037975214010572330339688602540612259865551284483747908914295585613690509155734878156591431384483961171098285033479881026450599153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34357214501 : Int) * (2705299521990914452401995725111308205592382924199717171974271729378429539505540778357276869136493960022440446176506181963074001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) = N3.frac (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat)) = N3.frac (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((307311037975214010572330339688602540612259865551284483747908914295585613690509155734878156591431384483961171098285033479881026450599153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) - ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat))) = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((307311037975214010572330339688602540612259865551284483747908914295585613690509155734878156591431384483961171098285033479881026450599153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (92946555966494614414316321808134248120258907898459306641053159459514927091306518000023459807168229631581905182784368200457870713693288501 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4829711229990504378365091598307884356704972214536392623991849150753641070618309054292681417273529471351254530594485205134075740250367994078394361350430327752029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) + ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat))) = N3.frac (4829711229990504378365091598307884356704972214536392623991849150753641070618309054292681417273529471351254530594485205134075740250367994078394361350430327752029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17178607251 : Int) * 1099511627776 - (34357214501 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082F01AtanUp - q11EdgeS001G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4829711229990504378365091598307884356704972214536392623991849150753641070618309054292681417273529471351254530594485205134075740250367994078394361350430327752029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) + ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F01AtanUp - q11EdgeS001G029082F01AtanDown)) = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082F01AtanSeries.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea0614a135cfbf5
  have hBridge52 : q11EdgeS001G029082F01AtanSeries.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a4b5af17f8b421
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) - ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat))) = q11EdgeS001G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanH0) + ((q11EdgeS001G029082F01AtanDown * q11EdgeS001G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F01AtanUp - q11EdgeS001G029082F01AtanDown)) = q11EdgeS001G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_525a8f4727e432a5 : q11EdgeS001G029082F01AtanShifted.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8ae76843e026b121 : q11EdgeS001G029082F01AtanShifted.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanShifted_exact : atanS q11EdgeS001G029082F01AtanReduced = q11EdgeS001G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082F01AtanReduced q11EdgeS001G029082F01AtanRatio q11EdgeS001G029082F01AtanIndex q11EdgeS001G029082F01AtanSeries q11EdgeS001G029082F01AtanShifted
    q11EdgeS001G029082F01AtanIndex_exact q11EdgeS001G029082F01AtanRatio_exact q11EdgeS001G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01AtanSeries.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ea0614a135cfbf5
  have hBridge5 : q11EdgeS001G029082F01AtanSeries.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7a4b5af17f8b421
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082F01AtanSeries.lo) = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082F01AtanSeries.hi) = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082F01AtanShifted.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_525a8f4727e432a5
  have hBridge17 : q11EdgeS001G029082F01AtanShifted.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ae76843e026b121
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082F01AtanSeries.lo) = q11EdgeS001G029082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082F01AtanSeries.hi) = q11EdgeS001G029082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6472cb020780b0ee : q11EdgeS001G029082F01AtanPositive.lo = N3.frac (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed9fdeacc2aae446 : q11EdgeS001G029082F01AtanPositive.hi = N3.frac (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F01AtanPositive_exact : atanP q11EdgeS001G029082F01AtanMagnitude = q11EdgeS001G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082F01AtanMagnitude q11EdgeS001G029082F01AtanReduced q11EdgeS001G029082F01AtanShifted q11EdgeS001G029082F01AtanPositive
    q11EdgeS001G029082F01AtanReduced_exact q11EdgeS001G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01AtanMagnitude = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (48878034375704919989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47350707998204919988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082F01AtanShifted.lo = N3.frac (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_525a8f4727e432a5
  have hBridge24 : q11EdgeS001G029082F01AtanShifted.hi = N3.frac (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8ae76843e026b121
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4829711230131123541814075468370468403921005390778838227328192776244091795864633924267817759631848659763749526435379609246439501578693448142867902162052168729949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F01AtanShifted.hi) = N3.frac (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4829711229990504377720971965460076678813760104406022284518454919017318075595810659238242972530775301611091954130809373787213137333672322449221317304535838440099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F01AtanShifted.lo) = N3.frac (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082F01AtanPositive.lo = N3.frac (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6472cb020780b0ee
  have hBridge46 : q11EdgeS001G029082F01AtanPositive.hi = N3.frac (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed9fdeacc2aae446
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F01AtanShifted.hi) = q11EdgeS001G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F01AtanShifted.lo) = q11EdgeS001G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082F01AtanValue_exact : atanI q11EdgeS001G029082F01AtanArgument = q11EdgeS001G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082F01AtanArgument q11EdgeS001G029082F01AtanMagnitude q11EdgeS001G029082F01AtanPositive q11EdgeS001G029082F01AtanValue
    q11EdgeS001G029082F01AtanMagnitude_exact q11EdgeS001G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01AtanArgument = N3.frac (48878034375704919989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (48878034375704919989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48878034375704919989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F01AtanPositive.lo = N3.frac (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6472cb020780b0ee
  have hBridge10 : q11EdgeS001G029082F01AtanPositive.hi = N3.frac (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed9fdeacc2aae446
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692762787476 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 956862084516606671868293689747228669905132497089799827318408605054314961330916132098485359534381891845940839918286441676217030845180846303206167116396509120112748749737951232 rfl
  have hInt13 : (4540155164575401625568757630366428606411196976322860717703041069669467358680708756953990900850710337352012383814618462638789474424750270244467249792107186660233296049700686807 : Int) * 1099511627776 < ((1692762787476 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1992135514137027538826588908124755406326840322190397241527088588463491975850055174395852666642025163331292973812232426295986795577007304298537503388872329279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G029082F01AtanPositive.lo) = N3.frac (1692762787476) 1099511627776 := root129_rdn_cert (1692762787476 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692762787478 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 956862114237060184544611847892397828043600905385716961574127800670423284646990970497822974805291183849428903351097449554714539995809230530142625970633828025878453218101428223 rfl
  have hInt17 : (4540155164578083723287304793937058680180492565581233393341039500683798445806186686666803453662169724183721469657486471949161009632719826362847834217673562790169390195684062249 : Int) * 1099511627776 ≤ (1692762787478 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1992135484416574026150270749979586248188371913894480107271369392847383652533980335996515051371115871327804910379421418417489286426378920071601044534635010374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G029082F01AtanPositive.hi) = N3.frac (1692762787478) 1099511627776 := root129_rup_cert (1692762787478 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082F01AtanValue.lo = N3.frac (423190696869) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082F01AtanValue.hi = N3.frac (846381393739) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692762787476 : Int) * 274877906944 = (423190696869 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082F01AtanPositive.lo) = q11EdgeS001G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692762787478 : Int) * 549755813888 = (846381393739 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082F01AtanPositive.hi) = q11EdgeS001G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082F01 : EV := ⟨⟨((1754955413855 : Rat) / 1099511627776), ((438738853465 : Rat) / 274877906944)⟩, ⟨((2993408464335 : Rat) / 2199023255552), ((2993408464337 : Rat) / 2199023255552)⟩, ⟨((423190696869 : Rat) / 274877906944), ((846381393739 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082F01AtU_exact : edge q11EdgeS001G029082F01U q11EdgeS001G029082Y = q11EdgeS001G029082F01 := by
  refine q11Edge082_exact q11EdgeS001G029082F01U q11EdgeS001G029082Y q11EdgeS001G029082F01LogArgument q11EdgeS001G029082F01AtanArgument q11EdgeS001G029082F01LogValue q11EdgeS001G029082F01AtanValue q11EdgeS001G029082F01
    q11EdgeS001G029082F01LogArgument_exact q11EdgeS001G029082F01AtanArgument_exact q11EdgeS001G029082F01LogValue_exact q11EdgeS001G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F01U = N3.frac (48878034375704919989) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (48878034375704919989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48878034375704919989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082F01LogValue.lo = N3.frac (2993408464335) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082F01LogValue.hi = N3.frac (2993408464337) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993408464335 : Int) * (2199023255552 : Int) = (2993408464335 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) = N3.frac (2993408464335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993408464337 : Int) * (2199023255552 : Int) = (2993408464337 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) = N3.frac (2993408464337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082F01AtanValue.lo = N3.frac (423190696869) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082F01AtanValue.hi = N3.frac (846381393739) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993408464335 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794385208783 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (794385208783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48878034375704919989 : Int) * (794385208783 : Int) * (27566045776072129981563535360000 : Int) = (38827987542447003928262075063387 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (38827987542447003928262075063387) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (423190696869 : Int) * (21535973262556351548096512 : Int) = (4039689462753939762796875 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.lo) = N3.frac (4039689462753939762796875) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((38827987542447003928262075063387 : Int) * 21535973262556351548096512 + (4039689462753939762796875 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (43998790054772046824642075063387 : Int) * 27566045776072129981563535360000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.lo)) = N3.frac (43998790054772046824642075063387) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993408464337 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794385208785 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (794385208785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5513209155214425996312707072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (48878034375704919989 : Int) * (794385208785 : Int) * (5513209155214425996312707072000 : Int) = (7765597508508951999402696980673 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (7765597508508951999402696980673) (5513209155214425996312707072000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (846381393739 : Int) * (43071946525112703096193024 : Int) = (8079378925517425315453125 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.hi) = N3.frac (8079378925517425315453125) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5513209155214425996312707072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5513209155214425996312707072000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7765597508508951999402696980673 : Int) * 43071946525112703096193024 + (8079378925517425315453125 : Int) * 5513209155214425996312707072000) * (5513209155214425996312707072000 : Int) = (8799758010975182439780696980673 : Int) * 5513209155214425996312707072000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.hi)) = N3.frac (8799758010975182439780696980673) (5513209155214425996312707072000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1754955413855 : Int) * 27566045776072129981563535360000 ≤ (43998790054772046824642075063387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4353872659312263837292337037312 rfl
  have hInt80 : (43998790054772046824642075063387 : Int) * 1099511627776 < ((1754955413855 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23212173116759866144271198322687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.lo))) = N3.frac (1754955413855) 1099511627776 := root129_rdn_cert (1754955413855 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5513209155214425996312707072000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1754955413860 : Int)-1) * 5513209155214425996312707072000 < (8799758010975182439780696980673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1658175255749986161182531125247 rfl
  have hInt84 : (8799758010975182439780696980673 : Int) * 1099511627776 ≤ (1754955413860 : Int) * 5513209155214425996312707072000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3855033899464439835130175946752 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.hi))) = N3.frac (1754955413860) 1099511627776 := root129_rup_cert (1754955413860 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082F01.g.lo = N3.frac (1754955413855) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1754955413855 : Int) * 1099511627776 = (1754955413855 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.lo))) = q11EdgeS001G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082F01.g.hi = N3.frac (438738853465) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1754955413860 : Int) * 274877906944 = (438738853465 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F01AtanValue.hi))) = q11EdgeS001G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082F01.l.lo = N3.frac (2993408464335) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993408464335 : Int) * 2199023255552 = (2993408464335 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.lo) = q11EdgeS001G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082F01.l.hi = N3.frac (2993408464337) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993408464337 : Int) * 2199023255552 = (2993408464337 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F01LogValue.hi) = q11EdgeS001G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082F01.a.lo = N3.frac (423190696869) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423190696869 : Int) * 274877906944 = (423190696869 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082F01AtanValue.lo = q11EdgeS001G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082F01.a.hi = N3.frac (846381393739) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846381393739 : Int) * 549755813888 = (846381393739 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082F01AtanValue.hi = q11EdgeS001G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082F01_exact : edge (q11EdgeS001G029082X + frequencyEdge 1) q11EdgeS001G029082Y = q11EdgeS001G029082F01 := by
  rw [q11EdgeS001G029082F01U_exact]
  exact q11EdgeS001G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
