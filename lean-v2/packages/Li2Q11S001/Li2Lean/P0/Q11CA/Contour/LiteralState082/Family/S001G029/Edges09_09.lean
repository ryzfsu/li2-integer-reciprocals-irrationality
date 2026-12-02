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
def q11EdgeS001G029082F00U : Rat := ((36342448084621114989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082F00LogArgument : Rat := ((1323106258646788222046489245981560470121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082F00AtanArgument : Rat := ((1730592765934338809 : Rat) / 72729827500000000)
theorem q11EdgeS001G029082F00U_exact : q11EdgeS001G029082X + frequencyEdge 0 = q11EdgeS001G029082F00U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 2 + (1 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (36342448084621114989 : Int) * 12535586291083805000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G029082X + frequencyEdge 0) = N3.frac (36342448084621114989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082F00U = N3.frac (36342448084621114989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36342448084621114989 : Int) * 12535586291083805000 = (36342448084621114989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X + frequencyEdge 0) = q11EdgeS001G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082F00LogArgument_exact : q11EdgeS001G029082F00U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082F00LogArgument := by
  have hBridge1 : q11EdgeS001G029082F00U = N3.frac (36342448084621114989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36342448084621114989 : Int) * (36342448084621114989 : Int) * (157140923661208226299241533278025000000 : Int) = (1320773532783380949540239245981560470121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082F00U * q11EdgeS001G029082F00U) = N3.frac (1320773532783380949540239245981560470121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00U ^ 2) = (q11EdgeS001G029082F00U * q11EdgeS001G029082F00U) := pow_two q11EdgeS001G029082F00U
  have hBridge8 : (q11EdgeS001G029082F00U ^ 2) = N3.frac (1320773532783380949540239245981560470121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1320773532783380949540239245981560470121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082F00U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082F00LogArgument = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 = (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082F00U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082F00AtanArgument_exact : q11EdgeS001G029082F00U / q11EdgeS001G029082Y = q11EdgeS001G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G029082F00U = N3.frac (36342448084621114989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36342448084621114989 : Int) * 2507117258216761 * (72729827500000000 : Int) = (1730592765934338809 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082F00U / q11EdgeS001G029082Y) = N3.frac (1730592765934338809) (72729827500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082F00AtanArgument = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hInt10 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1730592765934338809 : Int) * 72729827500000000 = (1730592765934338809 : Int) * 72729827500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082F00U / q11EdgeS001G029082Y) = q11EdgeS001G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082F00LogK : Int := 3
def q11EdgeS001G029082F00LogDown : Rat := ((578609108575 : Rat) / 549755813888)
def q11EdgeS001G029082F00LogUp : Rat := ((1157218217151 : Rat) / 1099511627776)
def q11EdgeS001G029082F00LogY : Rat := ((28853294687 : Rat) / 1128364922463)
theorem q11EdgeS001G029082F00LogK_exact : logRed q11EdgeS001G029082F00LogArgument = q11EdgeS001G029082F00LogK := by
  have hBridge1 : q11EdgeS001G029082F00LogArgument = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7968994009690769165416963009885223719 : Int) * 1323106258646788222046489245981560470121 + (67097899157528417370113698525715311396 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082F00LogArgument.num = (1323106258646788222046489245981560470121 : Int) ∧ q11EdgeS001G029082F00LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-7968994009690769165416963009885223719) (67097899157528417370113698525715311396) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1323106258646788222046489245981560470121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1323106258646788222046489245981560470121 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1323106258646788222046489245981560470121 = 129 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1323106258646788222046489245981560470121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082F00LogArgument / pow2z (3 : Int)) = N3.frac (1323106258646788222046489245981560470121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (1323106258646788222046489245981560470121 : Int) * 3 ≤ (4 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059190781218298575436261326952118589637 rfl
  have hBridge42 : (q11EdgeS001G029082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1257127389289665810393932266224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257127389289665810393932266224199999999 rfl
  have hInt45 : (2 : Int) * 1257127389289665810393932266224200000000 ≤ (1323106258646788222046489245981560470121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1455063997361033045351603205496281410363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1323106258646788222046489245981560470121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G029082F00LogDown_exact : rdn (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK) = q11EdgeS001G029082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogArgument = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1323106258646788222046489245981560470121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK) = N3.frac (1323106258646788222046489245981560470121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257127389289665810393932266224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157218217150 : Int) * 1257127389289665810393932266224200000000 ≤ (1323106258646788222046489245981560470121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1122319033304084497436533198286521680896 rfl
  have hInt18 : (1323106258646788222046489245981560470121 : Int) * 1099511627776 < ((1157218217150 : Int)+1) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134808355985581312957399067937678319103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK)) = N3.frac (1157218217150) 1099511627776 := root129_rdn_cert (1157218217150 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F00LogDown = N3.frac (578609108575) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157218217150 : Int) * 549755813888 = (578609108575 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK)) = q11EdgeS001G029082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F00LogUp_exact : rup (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK) = q11EdgeS001G029082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogArgument = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1323106258646788222046489245981560470121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (1323106258646788222046489245981560470121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK) = N3.frac (1323106258646788222046489245981560470121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1257127389289665810393932266224200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157218217151 : Int)-1) * 1257127389289665810393932266224200000000 < (1323106258646788222046489245981560470121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1122319033304084497436533198286521680895 rfl
  have hInt18 : (1323106258646788222046489245981560470121 : Int) * 1099511627776 ≤ (1157218217151 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134808355985581312957399067937678319104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK)) = N3.frac (1157218217151) 1099511627776 := root129_rup_cert (1157218217151 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082F00LogUp = N3.frac (1157218217151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157218217151 : Int) * 1099511627776 = (1157218217151 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082F00LogArgument / pow2z q11EdgeS001G029082F00LogK)) = q11EdgeS001G029082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082F00LogY_exact : logCoordinate q11EdgeS001G029082F00LogDown = q11EdgeS001G029082F00LogY := by
  have hBridge1 : q11EdgeS001G029082F00LogDown = N3.frac (578609108575) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((578609108575 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (28853294687 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082F00LogDown - (1 : Rat)) = N3.frac (28853294687) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((578609108575 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1128364922463 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082F00LogDown + (1 : Rat)) = N3.frac (1128364922463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28853294687 : Int) * 549755813888 * (1128364922463 : Int) = (28853294687 : Int) * 549755813888 * (1128364922463 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082F00LogDown - (1 : Rat)) / (q11EdgeS001G029082F00LogDown + (1 : Rat))) = N3.frac (28853294687) (1128364922463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082F00LogDown = ((q11EdgeS001G029082F00LogDown - (1 : Rat)) / (q11EdgeS001G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082F00LogDown = N3.frac (28853294687) (1128364922463) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt23 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28853294687 : Int) * 1128364922463 = (28853294687 : Int) * 1128364922463 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082F00LogDown = q11EdgeS001G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082F00LogH0 : Rat := ((61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428 : Rat) / 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565)
def q11EdgeS001G029082F00LogH1 : Rat := ((16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327 : Rat) / 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885)
def q11EdgeS001G029082F00LogH2 : Rat := ((7571323177043039371258355903694228492654675916319775732210524300204348128 : Rat) / 37838934207999713851805748898603452118116926416621681328900151551607159165)
def q11EdgeS001G029082F00LogH3 : Rat := ((5946900425681386441650096505995033297244463266877 : Rat) / 41607131692937807866920899502827883139215986306799)
def q11EdgeS001G029082F00LogH4 : Rat := ((518991629415663177174140 : Rat) / 4668427126898084007283353)
def q11EdgeS001G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F00LogP1 : Rat := ((832512614294862427969 : Rat) / 1273207398244932001986369)
def q11EdgeS001G029082F00LogP2 : Rat := ((693077252960066377444661653359773713464961 : Rat) / 1621057078945628877931983097512774667761661804161)
def q11EdgeS001G029082F00LogP3 : Rat := ((576995555770086539077855877636842409692574402946755708267894209 : Rat) / 2063941865890893482825768121742006479170014168179364436121826448269481409)
def q11EdgeS001G029082F00LogP4 : Rat := ((480356078570671838155609210660452599601880775555274004832586956581433859956574731521 : Rat) / 2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921)
def q11EdgeS001G029082F00LogP5 : Rat := ((399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849 : Rat) / 3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849)
def q11EdgeS001G029082F00LogP6 : Rat := ((332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681 : Rat) / 4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281)
theorem q11EdgeS001G029082F00LogH6_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 6 0 = q11EdgeS001G029082F00LogH6 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082F00LogH5_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 5 1 = q11EdgeS001G029082F00LogH5 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1273207398244932001986369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH6)) = q11EdgeS001G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 5 0 q11EdgeS001G029082F00LogH6 q11EdgeS001G029082F00LogH5 q11EdgeS001G029082F00LogH6_exact hBridge32
theorem q11EdgeS001G029082F00LogH4_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 4 2 = q11EdgeS001G029082F00LogH4 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH4 = N3.frac (518991629415663177174140) (4668427126898084007283353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14005281380694252021850059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (1 : Int) * (14005281380694252021850059 : Int) = (832512614294862427969 : Int) * 1273207398244932001986369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH5) = N3.frac (832512614294862427969) (14005281380694252021850059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14005281380694252021850059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4668427126898084007283353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14005281380694252021850059 + (832512614294862427969 : Int) * 9) * (4668427126898084007283353 : Int) = (518991629415663177174140 : Int) * 9 * 14005281380694252021850059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH5)) = N3.frac (518991629415663177174140) (4668427126898084007283353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4668427126898084007283353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4668427126898084007283353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518991629415663177174140 : Int) * 4668427126898084007283353 = (518991629415663177174140 : Int) * 4668427126898084007283353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH5)) = q11EdgeS001G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 4 1 q11EdgeS001G029082F00LogH5 q11EdgeS001G029082F00LogH4 q11EdgeS001G029082F00LogH5_exact hBridge32
theorem q11EdgeS001G029082F00LogH3_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 3 3 = q11EdgeS001G029082F00LogH3 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH3 = N3.frac (5946900425681386441650096505995033297244463266877) (41607131692937807866920899502827883139215986306799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH4 = N3.frac (518991629415663177174140) (4668427126898084007283353) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4668427126898084007283353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5943875956133972552417271357546840448459426615257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (518991629415663177174140 : Int) * (5943875956133972552417271357546840448459426615257 : Int) = (432067078201984176117878349741835540719521660 : Int) * 1273207398244932001986369 * 4668427126898084007283353 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH4) = N3.frac (432067078201984176117878349741835540719521660) (5943875956133972552417271357546840448459426615257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5943875956133972552417271357546840448459426615257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41607131692937807866920899502827883139215986306799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5943875956133972552417271357546840448459426615257 + (432067078201984176117878349741835540719521660 : Int) * 7) * (41607131692937807866920899502827883139215986306799 : Int) = (5946900425681386441650096505995033297244463266877 : Int) * 7 * 5943875956133972552417271357546840448459426615257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH4)) = N3.frac (5946900425681386441650096505995033297244463266877) (41607131692937807866920899502827883139215986306799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41607131692937807866920899502827883139215986306799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41607131692937807866920899502827883139215986306799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5946900425681386441650096505995033297244463266877 : Int) * 41607131692937807866920899502827883139215986306799 = (5946900425681386441650096505995033297244463266877 : Int) * 41607131692937807866920899502827883139215986306799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH4)) = q11EdgeS001G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 3 2 q11EdgeS001G029082F00LogH4 q11EdgeS001G029082F00LogH3 q11EdgeS001G029082F00LogH4_exact hBridge32
theorem q11EdgeS001G029082F00LogH2_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 2 4 = q11EdgeS001G029082F00LogH2 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH2 = N3.frac (7571323177043039371258355903694228492654675916319775732210524300204348128) (37838934207999713851805748898603452118116926416621681328900151551607159165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH3 = N3.frac (5946900425681386441650096505995033297244463266877) (41607131692937807866920899502827883139215986306799) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41607131692937807866920899502827883139215986306799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7567786841599942770361149779720690423623385283324336265780030310321431833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (5946900425681386441650096505995033297244463266877 : Int) * (7567786841599942770361149779720690423623385283324336265780030310321431833 : Int) = (707267088619320179441224794707613806258126599087893286098797976583259 : Int) * 1273207398244932001986369 * 41607131692937807866920899502827883139215986306799 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH3) = N3.frac (707267088619320179441224794707613806258126599087893286098797976583259) (7567786841599942770361149779720690423623385283324336265780030310321431833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7567786841599942770361149779720690423623385283324336265780030310321431833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37838934207999713851805748898603452118116926416621681328900151551607159165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7567786841599942770361149779720690423623385283324336265780030310321431833 + (707267088619320179441224794707613806258126599087893286098797976583259 : Int) * 5) * (37838934207999713851805748898603452118116926416621681328900151551607159165 : Int) = (7571323177043039371258355903694228492654675916319775732210524300204348128 : Int) * 5 * 7567786841599942770361149779720690423623385283324336265780030310321431833 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH3)) = N3.frac (7571323177043039371258355903694228492654675916319775732210524300204348128) (37838934207999713851805748898603452118116926416621681328900151551607159165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37838934207999713851805748898603452118116926416621681328900151551607159165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37838934207999713851805748898603452118116926416621681328900151551607159165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7571323177043039371258355903694228492654675916319775732210524300204348128 : Int) * 37838934207999713851805748898603452118116926416621681328900151551607159165 = (7571323177043039371258355903694228492654675916319775732210524300204348128 : Int) * 37838934207999713851805748898603452118116926416621681328900151551607159165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH3)) = q11EdgeS001G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 2 3 q11EdgeS001G029082F00LogH3 q11EdgeS001G029082F00LogH2 q11EdgeS001G029082F00LogH3_exact hBridge32
theorem q11EdgeS001G029082F00LogH1_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 1 5 = q11EdgeS001G029082F00LogH1 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH1 = N3.frac (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327) (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH2 = N3.frac (7571323177043039371258355903694228492654675916319775732210524300204348128) (37838934207999713851805748898603452118116926416621681328900151551607159165) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37838934207999713851805748898603452118116926416621681328900151551607159165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (7571323177043039371258355903694228492654675916319775732210524300204348128 : Int) * (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) = (6303222051791384232392083773747312435675629396334638577683226526882802548820015323872999992032 : Int) * 1273207398244932001986369 * 37838934207999713851805748898603452118116926416621681328900151551607159165 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH2) = N3.frac (6303222051791384232392083773747312435675629396334638577683226526882802548820015323872999992032) (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 + (6303222051791384232392083773747312435675629396334638577683226526882802548820015323872999992032 : Int) * 3) * (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) = (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327 : Int) * 3 * 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH2)) = N3.frac (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327) (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327 : Int) * 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 = (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327 : Int) * 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH2)) = q11EdgeS001G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 1 4 q11EdgeS001G029082F00LogH2 q11EdgeS001G029082F00LogH1 q11EdgeS001G029082F00LogH2_exact hBridge32
theorem q11EdgeS001G029082F00LogH0_exact : hsum (q11EdgeS001G029082F00LogY ^ 2) 0 6 = q11EdgeS001G029082F00LogH0 := by
  have hBridge1 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt2 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge6 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge8 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082F00LogH0 = N3.frac (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428) (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082F00LogH1 = N3.frac (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327) (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885) := rfl
  have hInt19 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (832512614294862427969 : Int) * (16065240213827948839765067741638059445254180599672671450791658832972208895244090853995920047799327 : Int) * (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) = (13374515129688860370205609414002421920507105590706784179828836575070741247397000792466367550437686339124890094504176863 : Int) * 1273207398244932001986369 * 48176810975328472366598026973592936398455514910829010436641926819335978278085812516016141143421885 := rfl
  have hBridge23 : ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH1) = N3.frac (13374515129688860370205609414002421920507105590706784179828836575070741247397000792466367550437686339124890094504176863) (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 + (13374515129688860370205609414002421920507105590706784179828836575070741247397000792466367550437686339124890094504176863 : Int) * 1) * (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) = (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428 : Int) * 1 * 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH1)) = N3.frac (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428) (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428 : Int) * 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 = (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428 : Int) * 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082F00LogY ^ 2) * q11EdgeS001G029082F00LogH1)) = q11EdgeS001G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 0 5 q11EdgeS001G029082F00LogH1 q11EdgeS001G029082F00LogH0 q11EdgeS001G029082F00LogH1_exact hBridge32
theorem q11EdgeS001G029082F00LogP0_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F00LogP0 := by
  have hBridge1 : q11EdgeS001G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082F00LogP1_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F00LogP1 := by
  have hBridge1 : q11EdgeS001G029082F00LogP1 = N3.frac (832512614294862427969) (1273207398244932001986369) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (832512614294862427969 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP0 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (832512614294862427969 : Int) * 1273207398244932001986369 = (832512614294862427969 : Int) * 1273207398244932001986369 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP0 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 0 q11EdgeS001G029082F00LogP0 q11EdgeS001G029082F00LogP1 q11EdgeS001G029082F00LogP0_exact hBridge19
theorem q11EdgeS001G029082F00LogP2_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F00LogP2 := by
  have hBridge1 : q11EdgeS001G029082F00LogP2 = N3.frac (693077252960066377444661653359773713464961) (1621057078945628877931983097512774667761661804161) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP1 = N3.frac (832512614294862427969) (1273207398244932001986369) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1621057078945628877931983097512774667761661804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (832512614294862427969 : Int) * (832512614294862427969 : Int) * (1621057078945628877931983097512774667761661804161 : Int) = (693077252960066377444661653359773713464961 : Int) * 1273207398244932001986369 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP1 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (693077252960066377444661653359773713464961) (1621057078945628877931983097512774667761661804161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1621057078945628877931983097512774667761661804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1621057078945628877931983097512774667761661804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (693077252960066377444661653359773713464961 : Int) * 1621057078945628877931983097512774667761661804161 = (693077252960066377444661653359773713464961 : Int) * 1621057078945628877931983097512774667761661804161 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP1 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 1 q11EdgeS001G029082F00LogP1 q11EdgeS001G029082F00LogP2 q11EdgeS001G029082F00LogP1_exact hBridge19
theorem q11EdgeS001G029082F00LogP3_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F00LogP3 := by
  have hBridge1 : q11EdgeS001G029082F00LogP3 = N3.frac (576995555770086539077855877636842409692574402946755708267894209) (2063941865890893482825768121742006479170014168179364436121826448269481409) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP2 = N3.frac (693077252960066377444661653359773713464961) (1621057078945628877931983097512774667761661804161) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (1621057078945628877931983097512774667761661804161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2063941865890893482825768121742006479170014168179364436121826448269481409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (693077252960066377444661653359773713464961 : Int) * (832512614294862427969 : Int) * (2063941865890893482825768121742006479170014168179364436121826448269481409 : Int) = (576995555770086539077855877636842409692574402946755708267894209 : Int) * 1621057078945628877931983097512774667761661804161 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP2 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (576995555770086539077855877636842409692574402946755708267894209) (2063941865890893482825768121742006479170014168179364436121826448269481409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2063941865890893482825768121742006479170014168179364436121826448269481409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2063941865890893482825768121742006479170014168179364436121826448269481409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (576995555770086539077855877636842409692574402946755708267894209 : Int) * 2063941865890893482825768121742006479170014168179364436121826448269481409 = (576995555770086539077855877636842409692574402946755708267894209 : Int) * 2063941865890893482825768121742006479170014168179364436121826448269481409 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP2 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 2 q11EdgeS001G029082F00LogP2 q11EdgeS001G029082F00LogP3 q11EdgeS001G029082F00LogP2_exact hBridge19
theorem q11EdgeS001G029082F00LogP4_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F00LogP4 := by
  have hBridge1 : q11EdgeS001G029082F00LogP4 = N3.frac (480356078570671838155609210660452599601880775555274004832586956581433859956574731521) (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP3 = N3.frac (576995555770086539077855877636842409692574402946755708267894209) (2063941865890893482825768121742006479170014168179364436121826448269481409) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (2063941865890893482825768121742006479170014168179364436121826448269481409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (576995555770086539077855877636842409692574402946755708267894209 : Int) * (832512614294862427969 : Int) * (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 : Int) = (480356078570671838155609210660452599601880775555274004832586956581433859956574731521 : Int) * 2063941865890893482825768121742006479170014168179364436121826448269481409 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP3 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (480356078570671838155609210660452599601880775555274004832586956581433859956574731521) (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (480356078570671838155609210660452599601880775555274004832586956581433859956574731521 : Int) * 2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 = (480356078570671838155609210660452599601880775555274004832586956581433859956574731521 : Int) * 2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP3 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 3 q11EdgeS001G029082F00LogP3 q11EdgeS001G029082F00LogP4 q11EdgeS001G029082F00LogP3_exact hBridge19
theorem q11EdgeS001G029082F00LogP5_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F00LogP5 := by
  have hBridge1 : q11EdgeS001G029082F00LogP5 = N3.frac (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849) (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP4 = N3.frac (480356078570671838155609210660452599601880775555274004832586956581433859956574731521) (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (480356078570671838155609210660452599601880775555274004832586956581433859956574731521 : Int) * (832512614294862427969 : Int) * (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 : Int) = (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849 : Int) * 2627826053199734856359892380377796530824846267863400569271377826509235178804680682691789516913921 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP4 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849) (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849 : Int) * 3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 = (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849 : Int) * 3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP4 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 4 q11EdgeS001G029082F00LogP4 q11EdgeS001G029082F00LogP5 q11EdgeS001G029082F00LogP4_exact hBridge19
theorem q11EdgeS001G029082F00LogP6_exact : (q11EdgeS001G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F00LogP6 := by
  have hBridge1 : q11EdgeS001G029082F00LogP6 = N3.frac (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681) (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281) := rfl
  have hBridge2 : q11EdgeS001G029082F00LogP5 = N3.frac (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849) (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849) := rfl
  have hBridge3 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hInt4 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge8 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge10 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge9.trans hBridge8
  have hInt11 : (3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399902494763298355336127192083505206809337775340916831508518436833920836009479928239079056135076376310849 : Int) * (832512614294862427969 : Int) * (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 : Int) = (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681 : Int) * 3345767572234682686838031996487085865388366838063025821452067202847050984161549734911187988653790499342125749294788342849 * 1273207398244932001986369 := rfl
  have hBridge15 : (q11EdgeS001G029082F00LogP5 * (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681) (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681 : Int) * 4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 = (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681 : Int) * 4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 := rfl
  have hBridge19 : (q11EdgeS001G029082F00LogP5 * (q11EdgeS001G029082F00LogY ^ 2)) = q11EdgeS001G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00LogY ^ 2) 5 q11EdgeS001G029082F00LogP5 q11EdgeS001G029082F00LogP6 q11EdgeS001G029082F00LogP5_exact hBridge19
def q11EdgeS001G029082F00LogPositive : QI := ⟨((2342613395649 : Rat) / 1099511627776), ((2342613395651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F00LogPositive_exact : logPos q11EdgeS001G029082F00LogArgument q11EdgeS001G029082F00LogK = q11EdgeS001G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082F00LogArgument q11EdgeS001G029082F00LogK q11EdgeS001G029082F00LogDown q11EdgeS001G029082F00LogUp q11EdgeS001G029082F00LogY q11EdgeS001G029082F00LogH0 q11EdgeS001G029082F00LogP6 q11EdgeS001G029082F00LogPositive
    q11EdgeS001G029082F00LogDown_exact q11EdgeS001G029082F00LogUp_exact q11EdgeS001G029082F00LogY_exact q11EdgeS001G029082F00LogH0_exact q11EdgeS001G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00LogDown = N3.frac (578609108575) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G029082F00LogUp = N3.frac (1157218217151) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082F00LogY = N3.frac (28853294687) (1128364922463) := rfl
  have hBridge7 : q11EdgeS001G029082F00LogH0 = N3.frac (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428) (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565) := rfl
  have hBridge8 : q11EdgeS001G029082F00LogP6 = N3.frac (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681) (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (578609108575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578609108574 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1128364922463 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128364922462 rfl
  have hInt15 : (0 : Int) * 1128364922463 ≤ (28853294687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28853294687 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G029082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28853294687 : Int) * (61352446672765538119067458878343909954040565803412846844134394222104338784209142140830912826203263507611430293832290462428 : Int) * (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) = (1770220223617756728607585084649111316435725071478085780315407633922606616202069680428864382813650777346225865757502075268614585520036 : Int) * 1128364922463 * 61339072157635849258697253268929907532120058697822140059954565385529268042961745140038446458652825821272305403737786285565 := rfl
  have hBridge21 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0) = N3.frac (1770220223617756728607585084649111316435725071478085780315407633922606616202069680428864382813650777346225865757502075268614585520036) (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1770220223617756728607585084649111316435725071478085780315407633922606616202069680428864382813650777346225865757502075268614585520036 : Int) * (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) = (3540440447235513457215170169298222632871450142956171560630815267845213232404139360857728765627301554692451731515004150537229171040072 : Int) * 1 * 69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) = N3.frac (3540440447235513457215170169298222632871450142956171560630815267845213232404139360857728765627301554692451731515004150537229171040072) (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4806672114229614355955702029368330675884084735926231618699118667729112706499624795338421514922850166930322975185871701597617131972751669521085980286630587103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28853294687 : Int) * (332923871378431045619546558323073996962597172033866220653806040764901546246167922762541658717211908332718043093557251215735681 : Int) * (4806672114229614355955702029368330675884084735926231618699118667729112706499624795338421514922850166930322975185871701597617131972751669521085980286630587103 : Int) = (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 1128364922463 * 4259856025777182938713213852232915002209050495371072195863876953314344237577321118938613936152006606327260425467524525373497277793630693796625281 := rfl
  have hBridge31 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) = N3.frac (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847) (4806672114229614355955702029368330675884084735926231618699118667729112706499624795338421514922850166930322975185871701597617131972751669521085980286630587103) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1128364922463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28853294687 : Int) * (28853294687 : Int) * (1273207398244932001986369 : Int) = (832512614294862427969 : Int) * 1128364922463 * 1128364922463 := rfl
  have hBridge36 : (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) = N3.frac (832512614294862427969) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G029082F00LogY ^ 2) = (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogY) := pow_two q11EdgeS001G029082F00LogY
  have hBridge38 : (q11EdgeS001G029082F00LogY ^ 2) = N3.frac (832512614294862427969) (1273207398244932001986369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1273207398244932001986369 - (832512614294862427969 : Int) * 1) * (1273207398244932001986369 : Int) = (1272374885630637139558400 : Int) * 1 * 1273207398244932001986369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2)) = N3.frac (1272374885630637139558400) (1273207398244932001986369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4806672114229614355955702029368330675884084735926231618699118667729112706499624795338421514922850166930322975185871701597617131972751669521085980286630587103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1273207398244932001986369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4803529173673824636038218867524543058891230604428941357350417150996382787839903193060571724046083348687530188081803391547484525816320526277064889750834380800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1272374885630637139558400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 1273207398244932001986369 * (4803529173673824636038218867524543058891230604428941357350417150996382787839903193060571724046083348687530188081803391547484525816320526277064889750834380800 : Int) = (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 4806672114229614355955702029368330675884084735926231618699118667729112706499624795338421514922850166930322975185871701597617131972751669521085980286630587103 * (1272374885630637139558400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))) = N3.frac (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847) (4803529173673824636038218867524543058891230604428941357350417150996382787839903193060571724046083348687530188081803391547484525816320526277064889750834380800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4803529173673824636038218867524543058891230604428941357350417150996382787839903193060571724046083348687530188081803391547484525816320526277064889750834380800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * (2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 : Int) = (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 1 * 4803529173673824636038218867524543058891230604428941357350417150996382787839903193060571724046083348687530188081803391547484525816320526277064889750834380800 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2)))) = N3.frac (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847) (2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G029082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G029082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G029082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G029082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157218217151 : Int) * 549755813888 - (578609108575 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157218217150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (578609108575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1157218217150 : Int) = (1 : Int) * 1099511627776 * (578609108575 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) / q11EdgeS001G029082F00LogDown) = N3.frac (1) (1157218217150) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3540440447235513457215170169298222632871450142956171560630815267845213232404139360857728765627301554692451731515004150537229171040072 : Int) * 2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 - (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595) * (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) = (1351430252740010471732805896540616012798587422401960409741746519391846038583458345300879692832583293802989499671775302952198926448333535654362012093505366123 : Int) * 69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 * 2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) = N3.frac (1351430252740010471732805896540616012798587422401960409741746519391846038583458345300879692832583293802989499671775302952198926448333535654362012093505366123) (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G029082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1351430252740010471732805896540616012798587422401960409741746519391846038583458345300879692832583293802989499671775302952198926448333535654362012093505366123 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) * (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Int) = (1073628422927589890123193824142776791538180345320607360427349547049819290997334561935581879487287169207091860946996344927436381380726384544484216004068642649160147494337663 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogK : Rat) * L2.lo)) = N3.frac (1073628422927589890123193824142776791538180345320607360427349547049819290997334561935581879487287169207091860946996344927436381380726384544484216004068642649160147494337663) (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3540440447235513457215170169298222632871450142956171560630815267845213232404139360857728765627301554692451731515004150537229171040072 : Int) * 2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 + (9605950569218755854970317334612286586068759121565977208459231502330439200382641719954269604081497590149544541060372480433310615393626847 : Int) * 69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595) * (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) = (1351430252740010471944136809063428641607934403763430714635259220066297537169561438352149355241001411641983430961568249935488906351661730223894845632165156757 : Int) * 69212857399103137162179082213187168399462409714575087815715359342545596237513673307814648715156772743255769182897843132494816001146595 * 2401764586836912318019109433762271529445615302214470678675208575498191393919951596530285862023041674343765094040901695773742262908160263138532444875417190400 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) = N3.frac (1351430252740010471944136809063428641607934403763430714635259220066297537169561438352149355241001411641983430961568249935488906351661730223894845632165156757) (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157218217150 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1351430252740010471944136809063428641607934403763430714635259220066297537169561438352149355241001411641983430961568249935488906351661730223894845632165156757 : Int) * 1157218217150 + (1 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) * (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) = (1351430252762840574394711625870537357604166149417385457447837987173228138888943561659332091257121121655013326010158667845546189840660393618285536757420103573 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 * 1157218217150 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) / q11EdgeS001G029082F00LogDown)) = N3.frac (1351430252762840574394711625870537357604166149417385457447837987173228138888943561659332091257121121655013326010158667845546189840660393618285536757420103573) (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G029082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1351430252762840574394711625870537357604166149417385457447837987173228138888943561659332091257121121655013326010158667845546189840660393618285536757420103573 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400) * (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Int) = (1073628422928025339775697104032752138128226452390187057238602079489136224299293925860559996751536898946043033962307466680112229607191163710218640964012109334141905052795777 : Int) * 26419410455206035498210203771384986823901768324359177465427294330480105333119467561833144482253458417781416034449918653511164891989762894523856893629589094400 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) / q11EdgeS001G029082F00LogDown)) + ((q11EdgeS001G029082F00LogK : Rat) * L2.hi)) = N3.frac (1073628422928025339775697104032752138128226452390187057238602079489136224299293925860559996751536898946043033962307466680112229607191163710218640964012109334141905052795777) (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342613395649 : Int) * 503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 ≤ (1073628422927589890123193824142776791538180345320607360427349547049819290997334561935581879487287169207091860946996344927436381380726384544484216004068642649160147494337663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52555513053495813699691024227469966264629358092827064537285928582551088229871034605405329079214969528108436076769451998245110556888457670306651162018650807451588113727488 rfl
  have hInt114 : (1073628422927589890123193824142776791538180345320607360427349547049819290997334561935581879487287169207091860946996344927436381380726384544484216004068642649160147494337663 : Int) * 1099511627776 < ((2342613395649 : Int)+1) * 503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451354751060999187105404720313411893016944287009848897251412159691071526308693028692498580265524151294443597051013725444518502037520777225854559730269349192548411886272511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogK : Rat) * L2.lo))) = N3.frac (2342613395649) 1099511627776 := root129_rdn_cert (2342613395649 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342613395651 : Int)-1) * 503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 < (1073628422928025339775697104032752138128226452390187057238602079489136224299293925860559996751536898946043033962307466680112229607191163710218640964012109334141905052795777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27427205177375637900314793417954249948609446090979678504193116706691233049569029702529696376755641754894052310130241717293520411508093000910092010449516773123988968701951 rfl
  have hInt118 : (1073628422928025339775697104032752138128226452390187057238602079489136224299293925860559996751536898946043033962307466680112229607191163710218640964012109334141905052795777 : Int) * 1099511627776 ≤ (2342613395651 : Int) * 503910264114495000805095744540881859281573645102675961788698088273622614538564063297903909344739120822552033127783177442763612594409234896161210892288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476483058937119362904780951122927609332964199011696283284504971566931381488995033595374212967983479067657980817652935725470092182901141895251118881838483226876011031298048 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) / q11EdgeS001G029082F00LogDown)) + ((q11EdgeS001G029082F00LogK : Rat) * L2.hi))) = N3.frac (2342613395651) 1099511627776 := root129_rup_cert (2342613395651 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G029082F00LogPositive.lo = N3.frac (2342613395649) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G029082F00LogPositive.hi = N3.frac (2342613395651) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342613395649 : Int) * 1099511627776 = (2342613395649 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogK : Rat) * L2.lo))) = q11EdgeS001G029082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342613395651 : Int) * 1099511627776 = (2342613395651 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082F00LogY * q11EdgeS001G029082F00LogP6) / ((1 : Rat) - (q11EdgeS001G029082F00LogY ^ 2))))) + ((q11EdgeS001G029082F00LogUp - q11EdgeS001G029082F00LogDown) / q11EdgeS001G029082F00LogDown)) + ((q11EdgeS001G029082F00LogK : Rat) * L2.hi))) = q11EdgeS001G029082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G029082F00LogValue : QI := ⟨((2342613395649 : Rat) / 1099511627776), ((2342613395651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G029082F00LogValue_exact : logI q11EdgeS001G029082F00LogArgument = q11EdgeS001G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082F00LogArgument q11EdgeS001G029082F00LogK q11EdgeS001G029082F00LogPositive q11EdgeS001G029082F00LogValue q11EdgeS001G029082F00LogK_exact q11EdgeS001G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00LogArgument = N3.frac (1323106258646788222046489245981560470121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (1323106258646788222046489245981560470121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1323106258646788222046489245981560470120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F00LogPositive.lo = N3.frac (2342613395649) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G029082F00LogPositive.hi = N3.frac (2342613395651) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G029082F00LogValue.lo = N3.frac (2342613395649) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G029082F00LogValue.hi = N3.frac (2342613395651) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342613395649 : Int) * 1099511627776 = (2342613395649 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G029082F00LogPositive.lo = q11EdgeS001G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2342613395651 : Int) * 1099511627776 = (2342613395651 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G029082F00LogPositive.hi = q11EdgeS001G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082F00AtanMagnitude : Rat := ((1730592765934338809 : Rat) / 72729827500000000)
def q11EdgeS001G029082F00AtanReduced : Rat := ((72729827500000000 : Rat) / 1730592765934338809)
def q11EdgeS001G029082F00AtanRatio : Rat := ((72729827500000000 : Rat) / 1730592765934338809)
def q11EdgeS001G029082F00AtanDown : Rat := ((46208034955 : Rat) / 1099511627776)
def q11EdgeS001G029082F00AtanUp : Rat := ((11552008739 : Rat) / 274877906944)
def q11EdgeS001G029082F00AtanIndex : Nat := 0
theorem q11EdgeS001G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082F00AtanArgument = q11EdgeS001G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082F00AtanArgument = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72729827500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72729827499999999 rfl
  have hInt5 : (0 : Int) * 72729827500000000 ≤ (1730592765934338809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730592765934338809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082F00AtanMagnitude = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hInt8 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1730592765934338809 : Int) * 72729827500000000 = (1730592765934338809 : Int) * 72729827500000000 := rfl
  have hBridge11 : q11EdgeS001G029082F00AtanArgument = q11EdgeS001G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082F00AtanMagnitude = q11EdgeS001G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G029082F00AtanMagnitude = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (72729827500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72729827499999999 rfl
  have hInt5 : (1 : Int) * 72729827500000000 < (1730592765934338809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657862938434338808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (72729827500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 72729827500000000 * (1730592765934338809 : Int) = (72729827500000000 : Int) * 1 * (1730592765934338809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082F00AtanMagnitude) = N3.frac (72729827500000000) (1730592765934338809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082F00AtanReduced = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hInt14 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (72729827500000000 : Int) * 1730592765934338809 = (72729827500000000 : Int) * 1730592765934338809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082F00AtanMagnitude) = q11EdgeS001G029082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082F00AtanIndex_exact : atIdx q11EdgeS001G029082F00AtanReduced = q11EdgeS001G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G029082F00AtanReduced = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1730592765934338809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730592765934338808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (72729827500000000 : Int) * 8 < (1 : Int) * 1730592765934338809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148754145934338808 rfl
  have hBridge13 : q11EdgeS001G029082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082F00AtanIndex]
theorem q11EdgeS001G029082F00AtanRatio_exact : (q11EdgeS001G029082F00AtanReduced - (q11EdgeS001G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082F00AtanReduced * ((q11EdgeS001G029082F00AtanIndex : Rat) / 4)) = q11EdgeS001G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G029082F00AtanReduced = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((72729827500000000 : Int) * 1 - (0 : Int) * 1730592765934338809) * (1730592765934338809 : Int) = (72729827500000000 : Int) * 1730592765934338809 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082F00AtanReduced - ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (72729827500000000) (1730592765934338809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72729827500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1730592765934338809 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082F00AtanReduced * ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082F00AtanReduced * ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (72729827500000000 : Int) * 1 * (1730592765934338809 : Int) = (72729827500000000 : Int) * 1730592765934338809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F00AtanReduced - ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F00AtanReduced * ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (72729827500000000) (1730592765934338809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082F00AtanRatio = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hInt35 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1730592765934338809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (72729827500000000 : Int) * 1730592765934338809 = (72729827500000000 : Int) * 1730592765934338809 := rfl
  have hBridge38 : ((q11EdgeS001G029082F00AtanReduced - ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082F00AtanReduced * ((q11EdgeS001G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082F00AtanDown_exact : rdn q11EdgeS001G029082F00AtanRatio = q11EdgeS001G029082F00AtanDown := by
  have hBridge1 : q11EdgeS001G029082F00AtanRatio = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hInt2 : 0 < (1730592765934338809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46208034955 : Int) * 1730592765934338809 ≤ (72729827500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1228627718914931405 rfl
  have hInt4 : (72729827500000000 : Int) * 1099511627776 < ((46208034955 : Int)+1) * 1730592765934338809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501965047019407403 rfl
  have hBridge5 : (rdn q11EdgeS001G029082F00AtanRatio) = N3.frac (46208034955) 1099511627776 := root129_rdn_cert (46208034955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46208034955 : Int) * 1099511627776 = (46208034955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082F00AtanRatio) = q11EdgeS001G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082F00AtanUp_exact : rup q11EdgeS001G029082F00AtanRatio = q11EdgeS001G029082F00AtanUp := by
  have hBridge1 : q11EdgeS001G029082F00AtanRatio = N3.frac (72729827500000000) (1730592765934338809) := rfl
  have hInt2 : 0 < (1730592765934338809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46208034956 : Int)-1) * 1730592765934338809 < (72729827500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1228627718914931404 rfl
  have hInt4 : (72729827500000000 : Int) * 1099511627776 ≤ (46208034956 : Int) * 1730592765934338809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 501965047019407404 rfl
  have hBridge5 : (rup q11EdgeS001G029082F00AtanRatio) = N3.frac (46208034956) 1099511627776 := root129_rup_cert (46208034956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082F00AtanUp = N3.frac (11552008739) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46208034956 : Int) * 274877906944 = (11552008739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082F00AtanRatio) = q11EdgeS001G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082F00AtanH0 : Rat := ((1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G029082F00AtanH1 : Rat := ((492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G029082F00AtanH2 : Rat := ((1222882451259613577168748755601752507694643415624712280616357082003695114893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G029082F00AtanH3 : Rat := ((144490190965004735109270783845996033871261275901199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G029082F00AtanH4 : Rat := ((13278967373311298405099711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082F00AtanP1 : Rat := ((2135182494402501852025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082F00AtanP2 : Rat := ((4559004284402889852654724641583554996600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082F00AtanP3 : Rat := ((9734306139963055324260680468055237098131669224373944141772515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082F00AtanP4 : Rat := ((20784520065203905784628357061011729279229077016880287171361737281058805455305750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082F00AtanP5 : Rat := ((44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082F00AtanP6 : Rat := ((94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082F00AtanH6_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 6 0 = q11EdgeS001G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082F00AtanH5_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 5 1 = q11EdgeS001G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2135182494402501852025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH6)) = q11EdgeS001G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 5 0 q11EdgeS001G029082F00AtanH6 q11EdgeS001G029082F00AtanH5 q11EdgeS001G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5d0f85ec364eecbb : q11EdgeS001G029082F00AtanH4 = N3.frac (13278967373311298405099711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanH4_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 4 2 = q11EdgeS001G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH4 = N3.frac (13278967373311298405099711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d0f85ec364eecbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2135182494402501852025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2135182494402501852025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH5) = N3.frac (-2135182494402501852025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2135182494402501852025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278967373311298405099711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH5)) = N3.frac (13278967373311298405099711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278967373311298405099711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278967373311298405099711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH5)) = q11EdgeS001G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 4 1 q11EdgeS001G029082F00AtanH5 q11EdgeS001G029082F00AtanH4 q11EdgeS001G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fba57bc606e8a10 : q11EdgeS001G029082F00AtanH3 = N3.frac (144490190965004735109270783845996033871261275901199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanH3_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 3 3 = q11EdgeS001G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH3 = N3.frac (144490190965004735109270783845996033871261275901199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fba57bc606e8a10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH4 = N3.frac (13278967373311298405099711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d0f85ec364eecbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2135182494402501852025 : Int) * (13278967373311298405099711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28353018679236256127716370416569296382292264775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH4) = N3.frac (-28353018679236256127716370416569296382292264775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28353018679236256127716370416569296382292264775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144490190965004735109270783845996033871261275901199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH4)) = N3.frac (144490190965004735109270783845996033871261275901199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144490190965004735109270783845996033871261275901199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144490190965004735109270783845996033871261275901199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH4)) = q11EdgeS001G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 3 2 q11EdgeS001G029082F00AtanH4 q11EdgeS001G029082F00AtanH3 q11EdgeS001G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_713e054e60a2f534 : q11EdgeS001G029082F00AtanH2 = N3.frac (1222882451259613577168748755601752507694643415624712280616357082003695114893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanH2_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 2 4 = q11EdgeS001G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH2 = N3.frac (1222882451259613577168748755601752507694643415624712280616357082003695114893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_713e054e60a2f534
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH3 = N3.frac (144490190965004735109270783845996033871261275901199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fba57bc606e8a10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2135182494402501852025 : Int) * (144490190965004735109270783845996033871261275901199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-308512926361352646495282482618004754760584982018331472383203098418077975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH3) = N3.frac (-308512926361352646495282482618004754760584982018331472383203098418077975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-308512926361352646495282482618004754760584982018331472383203098418077975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222882451259613577168748755601752507694643415624712280616357082003695114893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH3)) = N3.frac (1222882451259613577168748755601752507694643415624712280616357082003695114893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222882451259613577168748755601752507694643415624712280616357082003695114893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222882451259613577168748755601752507694643415624712280616357082003695114893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH3)) = q11EdgeS001G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 2 3 q11EdgeS001G029082F00AtanH3 q11EdgeS001G029082F00AtanH2 q11EdgeS001G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d8456c532462d06c : q11EdgeS001G029082F00AtanH1 = N3.frac (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanH1_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 1 5 = q11EdgeS001G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH1 = N3.frac (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8456c532462d06c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH2 = N3.frac (1222882451259613577168748755601752507694643415624712280616357082003695114893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_713e054e60a2f534
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2135182494402501852025 : Int) * (1222882451259613577168748755601752507694643415624712280616357082003695114893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-522215440528309522123259337148280604046364479259406754663955937370611497329612872955975531941665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH2) = N3.frac (-522215440528309522123259337148280604046364479259406754663955937370611497329612872955975531941665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-522215440528309522123259337148280604046364479259406754663955937370611497329612872955975531941665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH2)) = N3.frac (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH2)) = q11EdgeS001G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 1 4 q11EdgeS001G029082F00AtanH2 q11EdgeS001G029082F00AtanH1 q11EdgeS001G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0721337975a8c7c6 : q11EdgeS001G029082F00AtanH0 = N3.frac (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanH0_exact : hsum (-q11EdgeS001G029082F00AtanDown ^ 2) 0 6 = q11EdgeS001G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge8 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (-2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082F00AtanH0 = N3.frac (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0721337975a8c7c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082F00AtanH1 = N3.frac (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d8456c532462d06c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2135182494402501852025 : Int) * (492890789857201919511126754788018257869178380185127383103102655469562145157998354182348266550407391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1052411786155319754126943742926020766551352804606418795751379521103062952536639209372887926349972711681500486895748316775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH1) = N3.frac (-1052411786155319754126943742926020766551352804606418795751379521103062952536639209372887926349972711681500486895748316775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1052411786155319754126943742926020766551352804606418795751379521103062952536639209372887926349972711681500486895748316775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH1)) = N3.frac (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082F00AtanDown ^ 2)) * q11EdgeS001G029082F00AtanH1)) = q11EdgeS001G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082F00AtanDown ^ 2) 0 5 q11EdgeS001G029082F00AtanH1 q11EdgeS001G029082F00AtanH0 q11EdgeS001G029082F00AtanH1_exact hBridge33
theorem q11EdgeS001G029082F00AtanP0_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a98d85eb8903d4f8 : q11EdgeS001G029082F00AtanP1 = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP1_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP1 = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a98d85eb8903d4f8
  have hBridge2 : q11EdgeS001G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP0 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2135182494402501852025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2135182494402501852025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP0 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 0 q11EdgeS001G029082F00AtanP0 q11EdgeS001G029082F00AtanP1 q11EdgeS001G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_434e10acc92fed76 : q11EdgeS001G029082F00AtanP2 = N3.frac (4559004284402889852654724641583554996600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP2_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP2 = N3.frac (4559004284402889852654724641583554996600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_434e10acc92fed76
  have hBridge2 : q11EdgeS001G029082F00AtanP1 = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a98d85eb8903d4f8
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2135182494402501852025 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4559004284402889852654724641583554996600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP1 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (4559004284402889852654724641583554996600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4559004284402889852654724641583554996600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4559004284402889852654724641583554996600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP1 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 1 q11EdgeS001G029082F00AtanP1 q11EdgeS001G029082F00AtanP2 q11EdgeS001G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b2eab9d98c1c90ee : q11EdgeS001G029082F00AtanP3 = N3.frac (9734306139963055324260680468055237098131669224373944141772515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP3_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP3 = N3.frac (9734306139963055324260680468055237098131669224373944141772515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2eab9d98c1c90ee
  have hBridge2 : q11EdgeS001G029082F00AtanP2 = N3.frac (4559004284402889852654724641583554996600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_434e10acc92fed76
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4559004284402889852654724641583554996600625 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9734306139963055324260680468055237098131669224373944141772515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP2 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (9734306139963055324260680468055237098131669224373944141772515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9734306139963055324260680468055237098131669224373944141772515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9734306139963055324260680468055237098131669224373944141772515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP2 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 2 q11EdgeS001G029082F00AtanP2 q11EdgeS001G029082F00AtanP3 q11EdgeS001G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25c86e4c6ff64615 : q11EdgeS001G029082F00AtanP4 = N3.frac (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP4_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP4 = N3.frac (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25c86e4c6ff64615
  have hBridge2 : q11EdgeS001G029082F00AtanP3 = N3.frac (9734306139963055324260680468055237098131669224373944141772515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2eab9d98c1c90ee
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9734306139963055324260680468055237098131669224373944141772515625 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP3 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP3 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 3 q11EdgeS001G029082F00AtanP3 q11EdgeS001G029082F00AtanP4 q11EdgeS001G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0e9cb5b4e5399aa5 : q11EdgeS001G029082F00AtanP5 = N3.frac (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP5_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP5 = N3.frac (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e9cb5b4e5399aa5
  have hBridge2 : q11EdgeS001G029082F00AtanP4 = N3.frac (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_25c86e4c6ff64615
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20784520065203905784628357061011729279229077016880287171361737281058805455305750390625 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP4 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP4 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 4 q11EdgeS001G029082F00AtanP4 q11EdgeS001G029082F00AtanP5 q11EdgeS001G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bb5ad95b9e9376f : q11EdgeS001G029082F00AtanP6 = N3.frac (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanP6_exact : (q11EdgeS001G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G029082F00AtanP6 = N3.frac (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0bb5ad95b9e9376f
  have hBridge2 : q11EdgeS001G029082F00AtanP5 = N3.frac (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0e9cb5b4e5399aa5
  have hBridge3 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46208034955 : Int) * (46208034955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2135182494402501852025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082F00AtanDown ^ 2) = (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanDown) := pow_two q11EdgeS001G029082F00AtanDown
  have hBridge10 : (q11EdgeS001G029082F00AtanDown ^ 2) = N3.frac (2135182494402501852025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44378743397780925991459148130230058779067370017358153525510037358130866989568194800290899613608929697265625 : Int) * (2135182494402501852025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082F00AtanP5 * (q11EdgeS001G029082F00AtanDown ^ 2)) = N3.frac (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082F00AtanP5 * (q11EdgeS001G029082F00AtanDown ^ 2)) = q11EdgeS001G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082F00AtanDown ^ 2) 5 q11EdgeS001G029082F00AtanP5 q11EdgeS001G029082F00AtanP6 q11EdgeS001G029082F00AtanP5_exact hBridge19
def q11EdgeS001G029082F00AtanSeries : QI := ⟨((1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Rat) / (9009 * 2 ^ 520)), ((1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G029082F00AtanShifted : QI := ⟨((1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Rat) / (9009 * 2 ^ 520)), ((1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G029082F00AtanPositive : QI := ⟨((4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G029082F00AtanValue : QI := ⟨((1680927966357 : Rat) / 1099511627776), ((1680927966359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1a8dd61b9e1898c2 : q11EdgeS001G029082F00AtanSeries.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a425880e4d9c34a9 : q11EdgeS001G029082F00AtanSeries.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanSeries_exact : atser q11EdgeS001G029082F00AtanRatio = q11EdgeS001G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082F00AtanRatio q11EdgeS001G029082F00AtanDown q11EdgeS001G029082F00AtanUp q11EdgeS001G029082F00AtanH0 q11EdgeS001G029082F00AtanP6 q11EdgeS001G029082F00AtanSeries
    q11EdgeS001G029082F00AtanDown_exact q11EdgeS001G029082F00AtanUp_exact q11EdgeS001G029082F00AtanH0_exact q11EdgeS001G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00AtanDown = N3.frac (46208034955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082F00AtanUp = N3.frac (11552008739) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G029082F00AtanH0 = N3.frac (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0721337975a8c7c6
  have hBridge7 : q11EdgeS001G029082F00AtanP6 = N3.frac (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0bb5ad95b9e9376f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46208034955 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46208034955 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (46208034955 : Int) * (1788446753728072332877425042455161208143934761626045475595895554561565739105134308668971341896785544473399397690218264592793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (82640610111423042922368452092160448126074968136455901974754741239709939372100456554945587290259922441165546436145551831883217785079315 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) = N3.frac (82640610111423042922368452092160448126074968136455901974754741239709939372100456554945587290259922441165546436145551831883217785079315) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46208034955 : Int) * (94756716026522438032222230590601820152202076655582832270066027380119108876543102312383089724642212954909233265196186640869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) = N3.frac (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat)) = N3.frac (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((82640610111423042922368452092160448126074968136455901974754741239709939372100456554945587290259922441165546436145551831883217785079315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) - ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat))) = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((82640610111423042922368452092160448126074968136455901974754741239709939372100456554945587290259922441165546436145551831883217785079315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4378521646374557523684746247458599200079576978324761009433112993338530855030754451214739139347168701088999689570434177233985281580810546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1298782775061266477369453655871993601599942656629565789201579304604280419067010659278350195779867462883561134119140258835590554145530956973279442507417453527095 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) + ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat))) = N3.frac (1298782775061266477369453655871993601599942656629565789201579304604280419067010659278350195779867462883561134119140258835590554145530956973279442507417453527095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11552008739 : Int) * 1099511627776 - (46208034955 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082F00AtanUp - q11EdgeS001G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1298782775061266477369453655871993601599942656629565789201579304604280419067010659278350195779867462883561134119140258835590554145530956973279442507417453527095 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) + ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F00AtanUp - q11EdgeS001G029082F00AtanDown)) = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082F00AtanSeries.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8dd61b9e1898c2
  have hBridge52 : q11EdgeS001G029082F00AtanSeries.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a425880e4d9c34a9
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) - ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat))) = q11EdgeS001G029082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanH0) + ((q11EdgeS001G029082F00AtanDown * q11EdgeS001G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G029082F00AtanUp - q11EdgeS001G029082F00AtanDown)) = q11EdgeS001G029082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_58bbd31dc3dc7581 : q11EdgeS001G029082F00AtanShifted.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6b561c9fbcf03527 : q11EdgeS001G029082F00AtanShifted.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanShifted_exact : atanS q11EdgeS001G029082F00AtanReduced = q11EdgeS001G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082F00AtanReduced q11EdgeS001G029082F00AtanRatio q11EdgeS001G029082F00AtanIndex q11EdgeS001G029082F00AtanSeries q11EdgeS001G029082F00AtanShifted
    q11EdgeS001G029082F00AtanIndex_exact q11EdgeS001G029082F00AtanRatio_exact q11EdgeS001G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00AtanSeries.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8dd61b9e1898c2
  have hBridge5 : q11EdgeS001G029082F00AtanSeries.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a425880e4d9c34a9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082F00AtanSeries.lo) = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082F00AtanSeries.hi) = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082F00AtanShifted.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58bbd31dc3dc7581
  have hBridge17 : q11EdgeS001G029082F00AtanShifted.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b561c9fbcf03527
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082F00AtanSeries.lo) = q11EdgeS001G029082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082F00AtanSeries.hi) = q11EdgeS001G029082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_221c8182120b20f8 : q11EdgeS001G029082F00AtanPositive.lo = N3.frac (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_275e43d38062b202 : q11EdgeS001G029082F00AtanPositive.hi = N3.frac (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082F00AtanPositive_exact : atanP q11EdgeS001G029082F00AtanMagnitude = q11EdgeS001G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082F00AtanMagnitude q11EdgeS001G029082F00AtanReduced q11EdgeS001G029082F00AtanShifted q11EdgeS001G029082F00AtanPositive
    q11EdgeS001G029082F00AtanReduced_exact q11EdgeS001G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00AtanMagnitude = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72729827500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72729827499999999 rfl
  have hInt7 : (1 : Int) * 72729827500000000 < (1730592765934338809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1657862938434338808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082F00AtanShifted.lo = N3.frac (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_58bbd31dc3dc7581
  have hBridge24 : q11EdgeS001G029082F00AtanShifted.hi = N3.frac (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b561c9fbcf03527
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1298782775089390310059250429884510411043149291878054909868848029702370564116275633273377464251531300566060133287319139658063306411196047786174150669741821722679 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F00AtanShifted.hi) = N3.frac (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1298782775061266471300822653996856873772884357651947297891285612646161659992716050511146430707241793499932686983964439126236984400909187326975842236414035558345 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F00AtanShifted.lo) = N3.frac (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082F00AtanPositive.lo = N3.frac (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_221c8182120b20f8
  have hBridge46 : q11EdgeS001G029082F00AtanPositive.hi = N3.frac (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_275e43d38062b202
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082F00AtanShifted.hi) = q11EdgeS001G029082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082F00AtanShifted.lo) = q11EdgeS001G029082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082F00AtanValue_exact : atanI q11EdgeS001G029082F00AtanArgument = q11EdgeS001G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082F00AtanArgument q11EdgeS001G029082F00AtanMagnitude q11EdgeS001G029082F00AtanPositive q11EdgeS001G029082F00AtanValue
    q11EdgeS001G029082F00AtanMagnitude_exact q11EdgeS001G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00AtanArgument = N3.frac (1730592765934338809) (72729827500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (72729827500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72729827499999999 rfl
  have hInt7 : (0 : Int) * 72729827500000000 ≤ (1730592765934338809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730592765934338809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082F00AtanPositive.lo = N3.frac (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_221c8182120b20f8
  have hBridge10 : q11EdgeS001G029082F00AtanPositive.hi = N3.frac (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_275e43d38062b202
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680927966357 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1089384810905160996171841958768398319350270090058409172757384362700684296297650365188940698659468355026494477718248969395110087031831842505539468680829220800112748749737951232 rfl
  have hInt13 : (4508413018172740721476308886907641000147182902595988534437048955177665886499069195451551982515257154310124125071309134768537303280698016697027620214724966584941738737688968057 : Int) * 1099511627776 < ((1680927966357 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1859612787748473214523040639103585756881702729221787896088112830817122640883320941305397327516938700150739336012269898577093739390356308096204201824439617599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G029082F00AtanPositive.lo) = N3.frac (1680927966357) 1099511627776 := root129_rdn_cert (1680927966357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680927966359 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1089385463459528888410041395663003176523003031099501542137804733251321446029613787376067778101921629791887603299216837807717657562069545839886727040140306105878453218101428223 rfl
  have hInt17 : (4508413018175422819761320195690976227596213282365639784390653965553994021055519694606762232405809981716059202338970449804004687445851662029777882323341929425460947507695780999 : Int) * 1099511627776 ≤ (1680927966359 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1859612135194105322284841202208980899708969788180695526707692460266485491151357519118270248074485425385346210431302030164486168860118604761856943465128532294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G029082F00AtanPositive.hi) = N3.frac (1680927966359) 1099511627776 := root129_rup_cert (1680927966359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082F00AtanValue.lo = N3.frac (1680927966357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082F00AtanValue.hi = N3.frac (1680927966359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680927966357 : Int) * 1099511627776 = (1680927966357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082F00AtanPositive.lo) = q11EdgeS001G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680927966359 : Int) * 1099511627776 = (1680927966359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082F00AtanPositive.hi) = q11EdgeS001G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082F00 : EV := ⟨⟨((206473558853 : Rat) / 549755813888), ((206473558855 : Rat) / 549755813888)⟩, ⟨((2342613395649 : Rat) / 2199023255552), ((2342613395651 : Rat) / 2199023255552)⟩, ⟨((1680927966357 : Rat) / 1099511627776), ((1680927966359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082F00AtU_exact : edge q11EdgeS001G029082F00U q11EdgeS001G029082Y = q11EdgeS001G029082F00 := by
  refine q11Edge082_exact q11EdgeS001G029082F00U q11EdgeS001G029082Y q11EdgeS001G029082F00LogArgument q11EdgeS001G029082F00AtanArgument q11EdgeS001G029082F00LogValue q11EdgeS001G029082F00AtanValue q11EdgeS001G029082F00
    q11EdgeS001G029082F00LogArgument_exact q11EdgeS001G029082F00AtanArgument_exact q11EdgeS001G029082F00LogValue_exact q11EdgeS001G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082F00U = N3.frac (36342448084621114989) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (36342448084621114989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36342448084621114989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082F00LogValue.lo = N3.frac (2342613395649) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G029082F00LogValue.hi = N3.frac (2342613395651) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2342613395649 : Int) * (2199023255552 : Int) = (2342613395649 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) = N3.frac (2342613395649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2342613395651 : Int) * (2199023255552 : Int) = (2342613395651 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) = N3.frac (2342613395651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082F00AtanValue.lo = N3.frac (1680927966357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082F00AtanValue.hi = N3.frac (1680927966359) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2342613395649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143590140097 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (143590140097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36342448084621114989 : Int) * (143590140097 : Int) * (27566045776072129981563535360000 : Int) = (5218417211938695212434856613933 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (5218417211938695212434856613933) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1680927966357 : Int) * (86143893050225406192386048 : Int) = (16045785135590491761046875 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.lo) = N3.frac (16045785135590491761046875) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5218417211938695212434856613933 : Int) * 86143893050225406192386048 + (16045785135590491761046875 : Int) * 27566045776072129981563535360000) * (27566045776072129981563535360000 : Int) = (10353068455327652575969856613933 : Int) * 27566045776072129981563535360000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.lo)) = N3.frac (10353068455327652575969856613933) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2342613395651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143590140099 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (143590140099) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (672342579904198292233256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36342448084621114989 : Int) * (143590140099 : Int) * (672342579904198292233256960000 : Int) = (127278468585643417283026801071 : Int) * 12535586291083805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (127278468585643417283026801071) (672342579904198292233256960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1680927966359 : Int) * (86143893050225406192386048 : Int) = (16045785135609583340765625 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.hi) = N3.frac (16045785135609583340765625) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (672342579904198292233256960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27566045776072129981563535360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((127278468585643417283026801071 : Int) * 86143893050225406192386048 + (16045785135609583340765625 : Int) * 672342579904198292233256960000) * (27566045776072129981563535360000 : Int) = (10353068455406446777649098843911 : Int) * 672342579904198292233256960000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.hi)) = N3.frac (10353068455406446777649098843911) (27566045776072129981563535360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (412947117706 : Int) * 27566045776072129981563535360000 ≤ (10353068455327652575969856613933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13023245386767701271379347243008 rfl
  have hInt80 : (10353068455327652575969856613933 : Int) * 1099511627776 < ((412947117706 : Int)+1) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14542800389304428710184188116991 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.lo))) = N3.frac (412947117706) 1099511627776 := root129_rdn_cert (412947117706 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27566045776072129981563535360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((412947117710 : Int)-1) * 27566045776072129981563535360000 < (10353068455406446777649098843911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16960249006205368239999665831935 rfl
  have hInt84 : (10353068455406446777649098843911 : Int) * 1099511627776 ≤ (412947117710 : Int) * 27566045776072129981563535360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10605796769866761741563869528064 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.hi))) = N3.frac (412947117710) 1099511627776 := root129_rup_cert (412947117710 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082F00.g.lo = N3.frac (206473558853) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (412947117706 : Int) * 549755813888 = (206473558853 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.lo))) = q11EdgeS001G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082F00.g.hi = N3.frac (206473558855) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (412947117710 : Int) * 549755813888 = (206473558855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082F00AtanValue.hi))) = q11EdgeS001G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082F00.l.lo = N3.frac (2342613395649) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2342613395649 : Int) * 2199023255552 = (2342613395649 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.lo) = q11EdgeS001G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082F00.l.hi = N3.frac (2342613395651) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2342613395651 : Int) * 2199023255552 = (2342613395651 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082F00LogValue.hi) = q11EdgeS001G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082F00.a.lo = N3.frac (1680927966357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680927966357 : Int) * 1099511627776 = (1680927966357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082F00AtanValue.lo = q11EdgeS001G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082F00.a.hi = N3.frac (1680927966359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680927966359 : Int) * 1099511627776 = (1680927966359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082F00AtanValue.hi = q11EdgeS001G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082F00_exact : edge (q11EdgeS001G029082X + frequencyEdge 0) q11EdgeS001G029082Y = q11EdgeS001G029082F00 := by
  rw [q11EdgeS001G029082F00U_exact]
  exact q11EdgeS001G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
