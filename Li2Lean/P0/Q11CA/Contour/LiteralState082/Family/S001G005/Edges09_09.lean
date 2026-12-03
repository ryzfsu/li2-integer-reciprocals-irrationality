/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G005.Coordinates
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
def q11EdgeS001G005082F00U : Rat := ((14534131793647309951581 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082F00LogArgument : Rat := ((211400783150996622560138915602881796564399561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082F00AtanArgument : Rat := ((14534131793647309951581 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082F00U_exact : q11EdgeS001G005082X + frequencyEdge 0 = q11EdgeS001G005082F00U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 2 + (1 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (14534131793647309951581 : Int) * 5006094321461720845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G005082X + frequencyEdge 0) = N3.frac (14534131793647309951581) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082F00U = N3.frac (14534131793647309951581) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534131793647309951581 : Int) * 5006094321461720845000 = (14534131793647309951581 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X + frequencyEdge 0) = q11EdgeS001G005082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082F00LogArgument_exact : q11EdgeS001G005082F00U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082F00LogArgument := by
  have hBridge1 : q11EdgeS001G005082F00U = N3.frac (14534131793647309951581) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534131793647309951581 : Int) * (14534131793647309951581 : Int) * (25060980355371287241296828628707514025000000 : Int) = (211240986995109571143816415602881796564399561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082F00U * q11EdgeS001G005082F00U) = N3.frac (211240986995109571143816415602881796564399561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00U ^ 2) = (q11EdgeS001G005082F00U * q11EdgeS001G005082F00U) := pow_two q11EdgeS001G005082F00U
  have hBridge8 : (q11EdgeS001G005082F00U ^ 2) = N3.frac (211240986995109571143816415602881796564399561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt10 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79949022730000000 : Int) * (79949022730000000 : Int) * (1002439214214851489651873145148300561 : Int) = (6391846235482056652900000000000000 : Int) * 1001218864292344169 * 1001218864292344169 := rfl
  have hBridge14 : (q11EdgeS001G005082Y * q11EdgeS001G005082Y) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G005082Y ^ 2) = (q11EdgeS001G005082Y * q11EdgeS001G005082Y) := pow_two q11EdgeS001G005082Y
  have hBridge16 : (q11EdgeS001G005082Y ^ 2) = N3.frac (6391846235482056652900000000000000) (1002439214214851489651873145148300561) := hBridge15.trans hBridge14
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1002439214214851489651873145148300561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211240986995109571143816415602881796564399561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082F00U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082F00LogArgument = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 = (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082F00U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082F00AtanArgument_exact : q11EdgeS001G005082F00U / q11EdgeS001G005082Y = q11EdgeS001G005082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G005082F00U = N3.frac (14534131793647309951581) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534131793647309951581 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (14534131793647309951581 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082F00U / q11EdgeS001G005082Y) = N3.frac (14534131793647309951581) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082F00AtanArgument = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14534131793647309951581 : Int) * 399745113650000000000 = (14534131793647309951581 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082F00U / q11EdgeS001G005082Y) = q11EdgeS001G005082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082F00LogK : Int := 3
def q11EdgeS001G005082F00LogDown : Rat := ((1159360168175 : Rat) / 1099511627776)
def q11EdgeS001G005082F00LogUp : Rat := ((72460010511 : Rat) / 68719476736)
def q11EdgeS001G005082F00LogY : Rat := ((59848540399 : Rat) / 2258871795951)
theorem q11EdgeS001G005082F00LogK_exact : logRed q11EdgeS001G005082F00LogArgument = q11EdgeS001G005082F00LogK := by
  have hBridge1 : q11EdgeS001G005082F00LogArgument = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1459422506476916555351532743125782221661959 : Int) * 211400783150996622560138915602881796564399561 + (12310893526209769972823487768194379351442494 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082F00LogArgument.num = (211400783150996622560138915602881796564399561 : Int) ∧ q11EdgeS001G005082F00LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (-1459422506476916555351532743125782221661959) (12310893526209769972823487768194379351442494) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211400783150996622560138915602881796564399561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211400783150996622560138915602881796564399561 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211400783150996622560138915602881796564399561 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200487842842970297930374629029660112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211400783150996622560138915602881796564399561 : Int) * 1 * (200487842842970297930374629029660112200000000 : Int) = (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082F00LogArgument / pow2z (3 : Int)) = N3.frac (211400783150996622560138915602881796564399561) (200487842842970297930374629029660112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200487842842970297930374629029660112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200487842842970297930374629029660112199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211400783150996622560138915602881796564399561 : Int) * 3 ≤ (4 : Int) * 200487842842970297930374629029660112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167749021918891324041081769309995059106801317 rfl
  have hBridge42 : (q11EdgeS001G005082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200487842842970297930374629029660112200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200487842842970297930374629029660112199999999 rfl
  have hInt45 : (2 : Int) * 200487842842970297930374629029660112200000000 ≤ (211400783150996622560138915602881796564399561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233226663767049271819667488749325165293198683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G005082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211400783150996622560138915602881796564399561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G005082F00LogDown_exact : rdn (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK) = q11EdgeS001G005082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogArgument = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200487842842970297930374629029660112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211400783150996622560138915602881796564399561 : Int) * 1 * (200487842842970297930374629029660112200000000 : Int) = (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK) = N3.frac (211400783150996622560138915602881796564399561) (200487842842970297930374629029660112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200487842842970297930374629029660112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159360168175 : Int) * 200487842842970297930374629029660112200000000 ≤ (211400783150996622560138915602881796564399561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4476142687639194628063793760876492169806336 rfl
  have hInt18 : (211400783150996622560138915602881796564399561 : Int) * 1099511627776 < ((1159360168175 : Int)+1) * 200487842842970297930374629029660112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196011700155331103302310835268783620030193663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK)) = N3.frac (1159360168175) 1099511627776 := root129_rdn_cert (1159360168175 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F00LogDown = N3.frac (1159360168175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159360168175 : Int) * 1099511627776 = (1159360168175 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK)) = q11EdgeS001G005082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F00LogUp_exact : rup (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK) = q11EdgeS001G005082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G005082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G005082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogArgument = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200487842842970297930374629029660112200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211400783150996622560138915602881796564399561 : Int) * 1 * (200487842842970297930374629029660112200000000 : Int) = (211400783150996622560138915602881796564399561 : Int) * 25060980355371287241296828628707514025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK) = N3.frac (211400783150996622560138915602881796564399561) (200487842842970297930374629029660112200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200487842842970297930374629029660112200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159360168176 : Int)-1) * 200487842842970297930374629029660112200000000 < (211400783150996622560138915602881796564399561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4476142687639194628063793760876492169806335 rfl
  have hInt18 : (211400783150996622560138915602881796564399561 : Int) * 1099511627776 ≤ (1159360168176 : Int) * 200487842842970297930374629029660112200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196011700155331103302310835268783620030193664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK)) = N3.frac (1159360168176) 1099511627776 := root129_rup_cert (1159360168176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082F00LogUp = N3.frac (72460010511) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159360168176 : Int) * 68719476736 = (72460010511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082F00LogArgument / pow2z q11EdgeS001G005082F00LogK)) = q11EdgeS001G005082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082F00LogY_exact : logCoordinate q11EdgeS001G005082F00LogDown = q11EdgeS001G005082F00LogY := by
  have hBridge1 : q11EdgeS001G005082F00LogDown = N3.frac (1159360168175) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159360168175 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59848540399 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082F00LogDown - (1 : Rat)) = N3.frac (59848540399) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159360168175 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258871795951 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082F00LogDown + (1 : Rat)) = N3.frac (2258871795951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59848540399 : Int) * 1099511627776 * (2258871795951 : Int) = (59848540399 : Int) * 1099511627776 * (2258871795951 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082F00LogDown - (1 : Rat)) / (q11EdgeS001G005082F00LogDown + (1 : Rat))) = N3.frac (59848540399) (2258871795951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082F00LogDown = ((q11EdgeS001G005082F00LogDown - (1 : Rat)) / (q11EdgeS001G005082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082F00LogDown = N3.frac (59848540399) (2258871795951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt23 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59848540399 : Int) * 2258871795951 = (59848540399 : Int) * 2258871795951 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082F00LogDown = q11EdgeS001G005082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082F00LogH0 : Rat := ((443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604 : Rat) / 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795)
def q11EdgeS001G005082F00LogH1 : Rat := ((29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009 : Rat) / 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795)
def q11EdgeS001G005082F00LogH2 : Rat := ((3411432583574582167558275931226231752057167466149778834679988759439088678944 : Rat) / 17048609846697450776140336777232025364448960503443706258756716845677318110795)
def q11EdgeS001G005082F00LogH3 : Rat := ((95515741393318801172941942077650052023375587016957 : Rat) / 668245129410665513391452019745007721580127377952559)
def q11EdgeS001G005082F00LogH4 : Rat := ((2079990975039365725764860 : Rat) / 18709173231990619326646137)
def q11EdgeS001G005082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F00LogP1 : Rat := ((3581847787890735079201 : Rat) / 5102501790542896179994401)
def q11EdgeS001G005082F00LogP2 : Rat := ((12829633575617752314272152137693211742798401 : Rat) / 26035524522493461560705922847208093048576391348801)
def q11EdgeS001G005082F00LogP3 : Rat := ((45953794642275147963887524080278556242901750228150183956111157601 : Rat) / 132846310493746369684210416445963834008693198728132776042260131265018063201)
def q11EdgeS001G005082F00LogP4 : Rat := ((164599497684618352289821527428302304671695382990289504990372528905019470460686528156801 : Rat) / 677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601)
def q11EdgeS001G005082F00LogP5 : Rat := ((589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001 : Rat) / 3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001)
def q11EdgeS001G005082F00LogP6 : Rat := ((2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201 : Rat) / 17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401)
theorem q11EdgeS001G005082F00LogH6_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 6 0 = q11EdgeS001G005082F00LogH6 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082F00LogH5_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 5 1 = q11EdgeS001G005082F00LogH5 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5102501790542896179994401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH6)) = q11EdgeS001G005082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 5 0 q11EdgeS001G005082F00LogH6 q11EdgeS001G005082F00LogH5 q11EdgeS001G005082F00LogH6_exact hBridge32
theorem q11EdgeS001G005082F00LogH4_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 4 2 = q11EdgeS001G005082F00LogH4 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH4 = N3.frac (2079990975039365725764860) (18709173231990619326646137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56127519695971857979938411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (1 : Int) * (56127519695971857979938411 : Int) = (3581847787890735079201 : Int) * 5102501790542896179994401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH5) = N3.frac (3581847787890735079201) (56127519695971857979938411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56127519695971857979938411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18709173231990619326646137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56127519695971857979938411 + (3581847787890735079201 : Int) * 9) * (18709173231990619326646137 : Int) = (2079990975039365725764860 : Int) * 9 * 56127519695971857979938411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH5)) = N3.frac (2079990975039365725764860) (18709173231990619326646137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18709173231990619326646137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18709173231990619326646137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2079990975039365725764860 : Int) * 18709173231990619326646137 = (2079990975039365725764860 : Int) * 18709173231990619326646137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH5)) = q11EdgeS001G005082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 4 1 q11EdgeS001G005082F00LogH5 q11EdgeS001G005082F00LogH4 q11EdgeS001G005082F00LogH5_exact hBridge32
theorem q11EdgeS001G005082F00LogH3_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 3 3 = q11EdgeS001G005082F00LogH3 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH3 = N3.frac (95515741393318801172941942077650052023375587016957) (668245129410665513391452019745007721580127377952559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH4 = N3.frac (2079990975039365725764860) (18709173231990619326646137) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18709173231990619326646137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95463589915809359055921717106429674511446768278937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (2079990975039365725764860 : Int) * (95463589915809359055921717106429674511446768278937 : Int) = (7450211072777445288603567317196787418402676860 : Int) * 5102501790542896179994401 * 18709173231990619326646137 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH4) = N3.frac (7450211072777445288603567317196787418402676860) (95463589915809359055921717106429674511446768278937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95463589915809359055921717106429674511446768278937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (668245129410665513391452019745007721580127377952559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95463589915809359055921717106429674511446768278937 + (7450211072777445288603567317196787418402676860 : Int) * 7) * (668245129410665513391452019745007721580127377952559 : Int) = (95515741393318801172941942077650052023375587016957 : Int) * 7 * 95463589915809359055921717106429674511446768278937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH4)) = N3.frac (95515741393318801172941942077650052023375587016957) (668245129410665513391452019745007721580127377952559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (668245129410665513391452019745007721580127377952559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (668245129410665513391452019745007721580127377952559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95515741393318801172941942077650052023375587016957 : Int) * 668245129410665513391452019745007721580127377952559 = (95515741393318801172941942077650052023375587016957 : Int) * 668245129410665513391452019745007721580127377952559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH4)) = q11EdgeS001G005082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 3 2 q11EdgeS001G005082F00LogH4 q11EdgeS001G005082F00LogH3 q11EdgeS001G005082F00LogH4_exact hBridge32
theorem q11EdgeS001G005082F00LogH2_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 2 4 = q11EdgeS001G005082F00LogH2 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH2 = N3.frac (3411432583574582167558275931226231752057167466149778834679988759439088678944) (17048609846697450776140336777232025364448960503443706258756716845677318110795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH3 = N3.frac (95515741393318801172941942077650052023375587016957) (668245129410665513391452019745007721580127377952559) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (668245129410665513391452019745007721580127377952559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3409721969339490155228067355446405072889792100688741251751343369135463622159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (95515741393318801172941942077650052023375587016957 : Int) * (3409721969339490155228067355446405072889792100688741251751343369135463622159 : Int) = (342122847018402466041715155965335833475073092207516585729078060725011357 : Int) * 5102501790542896179994401 * 668245129410665513391452019745007721580127377952559 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH3) = N3.frac (342122847018402466041715155965335833475073092207516585729078060725011357) (3409721969339490155228067355446405072889792100688741251751343369135463622159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3409721969339490155228067355446405072889792100688741251751343369135463622159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17048609846697450776140336777232025364448960503443706258756716845677318110795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3409721969339490155228067355446405072889792100688741251751343369135463622159 + (342122847018402466041715155965335833475073092207516585729078060725011357 : Int) * 5) * (17048609846697450776140336777232025364448960503443706258756716845677318110795 : Int) = (3411432583574582167558275931226231752057167466149778834679988759439088678944 : Int) * 5 * 3409721969339490155228067355446405072889792100688741251751343369135463622159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH3)) = N3.frac (3411432583574582167558275931226231752057167466149778834679988759439088678944) (17048609846697450776140336777232025364448960503443706258756716845677318110795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17048609846697450776140336777232025364448960503443706258756716845677318110795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17048609846697450776140336777232025364448960503443706258756716845677318110795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3411432583574582167558275931226231752057167466149778834679988759439088678944 : Int) * 17048609846697450776140336777232025364448960503443706258756716845677318110795 = (3411432583574582167558275931226231752057167466149778834679988759439088678944 : Int) * 17048609846697450776140336777232025364448960503443706258756716845677318110795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH3)) = q11EdgeS001G005082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 2 3 q11EdgeS001G005082F00LogH3 q11EdgeS001G005082F00LogH2 q11EdgeS001G005082F00LogH3_exact hBridge32
theorem q11EdgeS001G005082F00LogH1_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 1 5 = q11EdgeS001G005082F00LogH1 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH1 = N3.frac (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009) (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH2 = N3.frac (3411432583574582167558275931226231752057167466149778834679988759439088678944) (17048609846697450776140336777232025364448960503443706258756716845677318110795) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17048609846697450776140336777232025364448960503443706258756716845677318110795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (3411432583574582167558275931226231752057167466149778834679988759439088678944 : Int) * (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) = (12219232253014992358837451336508545561838907554834404787178600328019088419101086287702446301043744 : Int) * 5102501790542896179994401 * 17048609846697450776140336777232025364448960503443706258756716845677318110795 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH2) = N3.frac (12219232253014992358837451336508545561838907554834404787178600328019088419101086287702446301043744) (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 + (12219232253014992358837451336508545561838907554834404787178600328019088419101086287702446301043744 : Int) * 3) * (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) = (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009 : Int) * 3 * 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH2)) = N3.frac (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009) (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009 : Int) * 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 = (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009 : Int) * 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH2)) = q11EdgeS001G005082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 1 4 q11EdgeS001G005082F00LogH2 q11EdgeS001G005082F00LogH1 q11EdgeS001G005082F00LogH2_exact hBridge32
theorem q11EdgeS001G005082F00LogH0_exact : hsum (q11EdgeS001G005082F00LogY ^ 2) 0 6 = q11EdgeS001G005082F00LogH0 := by
  have hBridge1 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt2 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge6 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge8 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082F00LogH0 = N3.frac (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604) (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082F00LogH1 = N3.frac (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009) (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795) := rfl
  have hInt19 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3581847787890735079201 : Int) * (29009073321933346103585482175537243752496302617844013972058933974546019500501765246429860765966930009 : Int) * (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) = (103906085106927093525592647307796181286659397856011924710781323911572439432387971635317036761315784479785496009913438642809 : Int) * 5102501790542896179994401 * 86990562269040993333679934172602205620803391130867538701815266122654001236247992480426474958997658795 := rfl
  have hBridge23 : ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH1) = N3.frac (103906085106927093525592647307796181286659397856011924710781323911572439432387971635317036761315784479785496009913438642809) (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 + (103906085106927093525592647307796181286659397856011924710781323911572439432387971635317036761315784479785496009913438642809 : Int) * 1) * (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) = (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604 : Int) * 1 * 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH1)) = N3.frac (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604) (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604 : Int) * 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 = (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604 : Int) * 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082F00LogY ^ 2) * q11EdgeS001G005082F00LogH1)) = q11EdgeS001G005082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 0 5 q11EdgeS001G005082F00LogH1 q11EdgeS001G005082F00LogH0 q11EdgeS001G005082F00LogH1_exact hBridge32
theorem q11EdgeS001G005082F00LogP0_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F00LogP0 := by
  have hBridge1 : q11EdgeS001G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082F00LogP1_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F00LogP1 := by
  have hBridge1 : q11EdgeS001G005082F00LogP1 = N3.frac (3581847787890735079201) (5102501790542896179994401) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3581847787890735079201 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 1 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP0 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3581847787890735079201 : Int) * 5102501790542896179994401 = (3581847787890735079201 : Int) * 5102501790542896179994401 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP0 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 0 q11EdgeS001G005082F00LogP0 q11EdgeS001G005082F00LogP1 q11EdgeS001G005082F00LogP0_exact hBridge19
theorem q11EdgeS001G005082F00LogP2_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F00LogP2 := by
  have hBridge1 : q11EdgeS001G005082F00LogP2 = N3.frac (12829633575617752314272152137693211742798401) (26035524522493461560705922847208093048576391348801) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP1 = N3.frac (3581847787890735079201) (5102501790542896179994401) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26035524522493461560705922847208093048576391348801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3581847787890735079201 : Int) * (3581847787890735079201 : Int) * (26035524522493461560705922847208093048576391348801 : Int) = (12829633575617752314272152137693211742798401 : Int) * 5102501790542896179994401 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP1 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (12829633575617752314272152137693211742798401) (26035524522493461560705922847208093048576391348801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26035524522493461560705922847208093048576391348801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26035524522493461560705922847208093048576391348801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12829633575617752314272152137693211742798401 : Int) * 26035524522493461560705922847208093048576391348801 = (12829633575617752314272152137693211742798401 : Int) * 26035524522493461560705922847208093048576391348801 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP1 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 1 q11EdgeS001G005082F00LogP1 q11EdgeS001G005082F00LogP2 q11EdgeS001G005082F00LogP1_exact hBridge19
theorem q11EdgeS001G005082F00LogP3_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F00LogP3 := by
  have hBridge1 : q11EdgeS001G005082F00LogP3 = N3.frac (45953794642275147963887524080278556242901750228150183956111157601) (132846310493746369684210416445963834008693198728132776042260131265018063201) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP2 = N3.frac (12829633575617752314272152137693211742798401) (26035524522493461560705922847208093048576391348801) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (26035524522493461560705922847208093048576391348801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132846310493746369684210416445963834008693198728132776042260131265018063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12829633575617752314272152137693211742798401 : Int) * (3581847787890735079201 : Int) * (132846310493746369684210416445963834008693198728132776042260131265018063201 : Int) = (45953794642275147963887524080278556242901750228150183956111157601 : Int) * 26035524522493461560705922847208093048576391348801 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP2 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (45953794642275147963887524080278556242901750228150183956111157601) (132846310493746369684210416445963834008693198728132776042260131265018063201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132846310493746369684210416445963834008693198728132776042260131265018063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132846310493746369684210416445963834008693198728132776042260131265018063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45953794642275147963887524080278556242901750228150183956111157601 : Int) * 132846310493746369684210416445963834008693198728132776042260131265018063201 = (45953794642275147963887524080278556242901750228150183956111157601 : Int) * 132846310493746369684210416445963834008693198728132776042260131265018063201 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP2 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 2 q11EdgeS001G005082F00LogP2 q11EdgeS001G005082F00LogP3 q11EdgeS001G005082F00LogP2_exact hBridge19
theorem q11EdgeS001G005082F00LogP4_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F00LogP4 := by
  have hBridge1 : q11EdgeS001G005082F00LogP4 = N3.frac (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801) (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP3 = N3.frac (45953794642275147963887524080278556242901750228150183956111157601) (132846310493746369684210416445963834008693198728132776042260131265018063201) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (132846310493746369684210416445963834008693198728132776042260131265018063201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45953794642275147963887524080278556242901750228150183956111157601 : Int) * (3581847787890735079201 : Int) * (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 : Int) = (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801 : Int) * 132846310493746369684210416445963834008693198728132776042260131265018063201 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP3 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801) (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801 : Int) * 677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 = (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801 : Int) * 677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP3 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 3 q11EdgeS001G005082F00LogP3 q11EdgeS001G005082F00LogP4 q11EdgeS001G005082F00LogP3_exact hBridge19
theorem q11EdgeS001G005082F00LogP5_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F00LogP5 := by
  have hBridge1 : q11EdgeS001G005082F00LogP5 = N3.frac (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001) (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP4 = N3.frac (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801) (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164599497684618352289821527428302304671695382990289504990372528905019470460686528156801 : Int) * (3581847787890735079201 : Int) * (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 : Int) = (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001 : Int) * 677848537161358389613090396150147056785480969850915885988170904851849360282451889457868636044137601 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP4 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001) (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001 : Int) * 3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 = (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001 : Int) * 3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP4 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 4 q11EdgeS001G005082F00LogP4 q11EdgeS001G005082F00LogP5 q11EdgeS001G005082F00LogP4_exact hBridge19
theorem q11EdgeS001G005082F00LogP6_exact : (q11EdgeS001G005082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F00LogP6 := by
  have hBridge1 : q11EdgeS001G005082F00LogP6 = N3.frac (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201) (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401) := rfl
  have hBridge2 : q11EdgeS001G005082F00LogP5 = N3.frac (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001) (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001) := rfl
  have hBridge3 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hInt4 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge8 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge10 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge9.trans hBridge8
  have hInt11 : (3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (589570346669576415695436964790356709095315516302599325209892849405556082738229091206397545463968855281796001 : Int) * (3581847787890735079201 : Int) * (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 : Int) = (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201 : Int) * 3458723374582714083272005393160266474452306145114270366017893456886579277037130386284178192252308333429903798484053053572001 * 5102501790542896179994401 := rfl
  have hBridge15 : (q11EdgeS001G005082F00LogP5 * (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201) (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201 : Int) * 17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 = (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201 : Int) * 17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 := rfl
  have hBridge19 : (q11EdgeS001G005082F00LogP5 * (q11EdgeS001G005082F00LogY ^ 2)) = q11EdgeS001G005082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00LogY ^ 2) 5 q11EdgeS001G005082F00LogP5 q11EdgeS001G005082F00LogP6 q11EdgeS001G005082F00LogP5_exact hBridge19
def q11EdgeS001G005082F00LogPositive : QI := ⟨((146540415851 : Rat) / 68719476736), ((1172323326809 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082F00LogPositive_exact : logPos q11EdgeS001G005082F00LogArgument q11EdgeS001G005082F00LogK = q11EdgeS001G005082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082F00LogArgument q11EdgeS001G005082F00LogK q11EdgeS001G005082F00LogDown q11EdgeS001G005082F00LogUp q11EdgeS001G005082F00LogY q11EdgeS001G005082F00LogH0 q11EdgeS001G005082F00LogP6 q11EdgeS001G005082F00LogPositive
    q11EdgeS001G005082F00LogDown_exact q11EdgeS001G005082F00LogUp_exact q11EdgeS001G005082F00LogY_exact q11EdgeS001G005082F00LogH0_exact q11EdgeS001G005082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00LogDown = N3.frac (1159360168175) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082F00LogUp = N3.frac (72460010511) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G005082F00LogY = N3.frac (59848540399) (2258871795951) := rfl
  have hBridge7 : q11EdgeS001G005082F00LogH0 = N3.frac (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604) (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795) := rfl
  have hBridge8 : q11EdgeS001G005082F00LogP6 = N3.frac (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201) (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159360168175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159360168174 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258871795951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258871795950 rfl
  have hInt15 : (0 : Int) * 2258871795951 ≤ (59848540399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59848540399 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G005082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59848540399 : Int) * (443973405823221901113432951436208660402665948020854042230340441624355912992530787544771518375807551907984106301463388647049604 : Int) * (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) = (26571160314492717801128875075607739083502624597427717240904981984078766041088007823624544238739089134614276316633042088262386177150951996 : Int) * 2258871795951 * 443869499738114974019907358788900864221379288622998030305629660300444340553098399573136201339046236123504320805453475208406795 := rfl
  have hBridge21 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0) = N3.frac (26571160314492717801128875075607739083502624597427717240904981984078766041088007823624544238739089134614276316633042088262386177150951996) (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (26571160314492717801128875075607739083502624597427717240904981984078766041088007823624544238739089134614276316633042088262386177150951996 : Int) * (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) = (53142320628985435602257750151215478167005249194855434481809963968157532082176015647249088477478178269228552633266084176524772354301903992 : Int) * 1 * 1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) = N3.frac (53142320628985435602257750151215478167005249194855434481809963968157532082176015647249088477478178269228552633266084176524772354301903992) (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39864890693169277461189737789879710801811524087755930530073415357020948112401638160409936163134049470483265436615913235844958657770001232895821943374312638242351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59848540399 : Int) * (2111751242024396094221379133543932841740500085772285398822628029773418383624296333763940006968561502824764564168527655124260075201 : Int) * (39864890693169277461189737789879710801811524087755930530073415357020948112401638160409936163134049470483265436615913235844958657770001232895821943374312638242351 : Int) = (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 2258871795951 * 17648142211800866820671915753156198455503748213639484563532861118884879957670248089783922522149841244938279647995520387911709158715652484809230366401 := rfl
  have hBridge31 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) = N3.frac (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199) (39864890693169277461189737789879710801811524087755930530073415357020948112401638160409936163134049470483265436615913235844958657770001232895821943374312638242351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258871795951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59848540399 : Int) * (59848540399 : Int) * (5102501790542896179994401 : Int) = (3581847787890735079201 : Int) * 2258871795951 * 2258871795951 := rfl
  have hBridge36 : (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) = N3.frac (3581847787890735079201) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G005082F00LogY ^ 2) = (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogY) := pow_two q11EdgeS001G005082F00LogY
  have hBridge38 : (q11EdgeS001G005082F00LogY ^ 2) = N3.frac (3581847787890735079201) (5102501790542896179994401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5102501790542896179994401 - (3581847787890735079201 : Int) * 1) * (5102501790542896179994401 : Int) = (5098919942755005444915200 : Int) * 1 * 5102501790542896179994401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2)) = N3.frac (5098919942755005444915200) (5102501790542896179994401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39864890693169277461189737789879710801811524087755930530073415357020948112401638160409936163134049470483265436615913235844958657770001232895821943374312638242351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5102501790542896179994401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39836906387351201157030079265097427014617815281946966979880069819312933211631709463243735052925057015148466206275589516589204678052471047255477689061909672755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5098919942755005444915200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 5102501790542896179994401 * (39836906387351201157030079265097427014617815281946966979880069819312933211631709463243735052925057015148466206275589516589204678052471047255477689061909672755200 : Int) = (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 39864890693169277461189737789879710801811524087755930530073415357020948112401638160409936163134049470483265436615913235844958657770001232895821943374312638242351 * (5098919942755005444915200 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))) = N3.frac (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199) (39836906387351201157030079265097427014617815281946966979880069819312933211631709463243735052925057015148466206275589516589204678052471047255477689061909672755200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39836906387351201157030079265097427014617815281946966979880069819312933211631709463243735052925057015148466206275589516589204678052471047255477689061909672755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * (19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 : Int) = (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 1 * 39836906387351201157030079265097427014617815281946966979880069819312933211631709463243735052925057015148466206275589516589204678052471047255477689061909672755200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2)))) = N3.frac (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199) (19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G005082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G005082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G005082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G005082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((72460010511 : Int) * 1099511627776 - (1159360168175 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159360168175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159360168175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159360168175 : Int) = (1 : Int) * 1099511627776 * (1159360168175 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) / q11EdgeS001G005082F00LogDown) = N3.frac (1) (1159360168175) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((53142320628985435602257750151215478167005249194855434481809963968157532082176015647249088477478178269228552633266084176524772354301903992 : Int) * 19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 - (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045) * (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) = (7390048321620397151394090185702986287135019873605447561054008434215999850952606307996046980467841491043557115979666106816582671313978662245419264929972168223927 : Int) * 1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 * 19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) = N3.frac (7390048321620397151394090185702986287135019873605447561054008434215999850952606307996046980467841491043557115979666106816582671313978662245419264929972168223927) (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G005082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7390048321620397151394090185702986287135019873605447561054008434215999850952606307996046980467841491043557115979666106816582671313978662245419264929972168223927 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) * (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Int) = (5671021679690580257658663950634726950261713557261161155585880304198221536994504399774831864674747294405924910113546186471051789323935475523738591994902293410117832268067638939 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogK : Rat) * L2.lo)) = N3.frac (5671021679690580257658663950634726950261713557261161155585880304198221536994504399774831864674747294405924910113546186471051789323935475523738591994902293410117832268067638939) (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((53142320628985435602257750151215478167005249194855434481809963968157532082176015647249088477478178269228552633266084176524772354301903992 : Int) * 19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 + (126385229520935496188586019523399680720249192857805587805993880675244204948667979169218751236470294624724074636303755212053018475649826545199 : Int) * 1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045) * (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) = (7390048321620397153163483398996083233775224146933043091137497134225278080236520637449465849749193199412619633290250231562719716222231235214161523589069739856713 : Int) * 1002644294041307695531673841574125419449043032942186342478413196188758753788491242521393982892265302453727017381523146418988111035041887045 * 19918453193675600578515039632548713507308907640973483489940034909656466605815854731621867526462528507574233103137794758294602339026235523627738844530954836377600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) = N3.frac (7390048321620397153163483398996083233775224146933043091137497134225278080236520637449465849749193199412619633290250231562719716222231235214161523589069739856713) (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159360168175 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7390048321620397153163483398996083233775224146933043091137497134225278080236520637449465849749193199412619633290250231562719716222231235214161523589069739856713 : Int) * 1159360168175 + (1 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) * (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) = (7390048321740661050598575391908560263664142595889624481054122802870960542871032016729206200245173419554563617196534852631713311852634450117317559960108722754377 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 * 1159360168175 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) / q11EdgeS001G005082F00LogDown)) = N3.frac (7390048321740661050598575391908560263664142595889624481054122802870960542871032016729206200245173419554563617196534852631713311852634450117317559960108722754377) (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G005082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7390048321740661050598575391908560263664142595889624481054122802870960542871032016729206200245173419554563617196534852631713311852634450117317559960108722754377 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200) * (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Int) = (5671021679692874109503885903516974142428574873075517003967945150792372153548901342711461065009286037956703598911927645601800338512636141527844826433792512154903761294388097381 : Int) * 139429172355729204049605277427840994551162353486814384429580244367595266240710983121353072685237699553019631721964563308062216373183648665394171911716683854643200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) / q11EdgeS001G005082F00LogDown)) + ((q11EdgeS001G005082F00LogK : Rat) * L2.hi)) = N3.frac (5671021679692874109503885903516974142428574873075517003967945150792372153548901342711461065009286037956703598911927645601800338512636141527844826433792512154903761294388097381) (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344646653616 : Int) * 2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 ≤ (5671021679690580257658663950634726950261713557261161155585880304198221536994504399774831864674747294405924910113546186471051789323935475523738591994902293410117832268067638939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 698972735785119919031575246318128859697918346046172900803180551752889847035152703046959555102713924840036920022688529271507129567546270741471848231040281027587675888931569664 rfl
  have hInt114 : (5671021679690580257658663950634726950261713557261161155585880304198221536994504399774831864674747294405924910113546186471051789323935475523738591994902293410117832268067638939 : Int) * 1099511627776 < ((2344646653616 : Int)+1) * 2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1960427676883665253423359397004644016110079424011779683074006116025035000390517598797695914510126719100309449185925120250553577013257574957727292541143782972412324111068430335 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogK : Rat) * L2.lo))) = N3.frac (2344646653616) 1099511627776 := root129_rdn_cert (2344646653616 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344646653618 : Int)-1) * 2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 < (5671021679692874109503885903516974142428574873075517003967945150792372153548901342711461065009286037956703598911927645601800338512636141527844826433792512154903761294388097381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561689099333305368145825715186517939777530459457795759648267931813960177900840075564201761144371513939026153841430211568119887576893752976327118503140553417601685262912454655 rfl
  have hInt118 : (5671021679692874109503885903516974142428574873075517003967945150792372153548901342711461065009286037956703598911927645601800338512636141527844826433792512154903761294388097381 : Int) * 1099511627776 ≤ (2344646653618 : Int) * 2659400412668785172454934643322772875807997770057952583877186667777924847425670301844655469612840643940346369208613649522060706580803845699199140772184064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097711313335479804309108928136254936030467310600156824228918735963964669524830226280453708468469130001320215367183437953940819003910092722872022269043510582398314737087545344 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) / q11EdgeS001G005082F00LogDown)) + ((q11EdgeS001G005082F00LogK : Rat) * L2.hi))) = N3.frac (2344646653618) 1099511627776 := root129_rup_cert (2344646653618 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G005082F00LogPositive.lo = N3.frac (146540415851) (68719476736) := rfl
  have hBridge121 : q11EdgeS001G005082F00LogPositive.hi = N3.frac (1172323326809) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344646653616 : Int) * 68719476736 = (146540415851 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogK : Rat) * L2.lo))) = q11EdgeS001G005082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344646653618 : Int) * 549755813888 = (1172323326809 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G005082F00LogY * q11EdgeS001G005082F00LogP6) / ((1 : Rat) - (q11EdgeS001G005082F00LogY ^ 2))))) + ((q11EdgeS001G005082F00LogUp - q11EdgeS001G005082F00LogDown) / q11EdgeS001G005082F00LogDown)) + ((q11EdgeS001G005082F00LogK : Rat) * L2.hi))) = q11EdgeS001G005082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G005082F00LogValue : QI := ⟨((146540415851 : Rat) / 68719476736), ((1172323326809 : Rat) / 549755813888)⟩
theorem q11EdgeS001G005082F00LogValue_exact : logI q11EdgeS001G005082F00LogArgument = q11EdgeS001G005082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082F00LogArgument q11EdgeS001G005082F00LogK q11EdgeS001G005082F00LogPositive q11EdgeS001G005082F00LogValue q11EdgeS001G005082F00LogK_exact q11EdgeS001G005082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00LogArgument = N3.frac (211400783150996622560138915602881796564399561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (211400783150996622560138915602881796564399561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211400783150996622560138915602881796564399560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F00LogPositive.lo = N3.frac (146540415851) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G005082F00LogPositive.hi = N3.frac (1172323326809) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G005082F00LogValue.lo = N3.frac (146540415851) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G005082F00LogValue.hi = N3.frac (1172323326809) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (146540415851 : Int) * 68719476736 = (146540415851 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G005082F00LogPositive.lo = q11EdgeS001G005082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1172323326809 : Int) * 549755813888 = (1172323326809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G005082F00LogPositive.hi = q11EdgeS001G005082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082F00AtanMagnitude : Rat := ((14534131793647309951581 : Rat) / 399745113650000000000)
def q11EdgeS001G005082F00AtanReduced : Rat := ((399745113650000000000 : Rat) / 14534131793647309951581)
def q11EdgeS001G005082F00AtanRatio : Rat := ((399745113650000000000 : Rat) / 14534131793647309951581)
def q11EdgeS001G005082F00AtanDown : Rat := ((15120421599 : Rat) / 549755813888)
def q11EdgeS001G005082F00AtanUp : Rat := ((30240843199 : Rat) / 1099511627776)
def q11EdgeS001G005082F00AtanIndex : Nat := 0
theorem q11EdgeS001G005082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082F00AtanArgument = q11EdgeS001G005082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082F00AtanArgument = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (14534131793647309951581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534131793647309951581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082F00AtanMagnitude = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534131793647309951581 : Int) * 399745113650000000000 = (14534131793647309951581 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082F00AtanArgument = q11EdgeS001G005082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082F00AtanMagnitude = q11EdgeS001G005082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G005082F00AtanMagnitude = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (14534131793647309951581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14134386679997309951580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (14534131793647309951581 : Int) = (399745113650000000000 : Int) * 1 * (14534131793647309951581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082F00AtanMagnitude) = N3.frac (399745113650000000000) (14534131793647309951581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082F00AtanReduced = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hInt14 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 14534131793647309951581 = (399745113650000000000 : Int) * 14534131793647309951581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082F00AtanMagnitude) = q11EdgeS001G005082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082F00AtanIndex_exact : atIdx q11EdgeS001G005082F00AtanReduced = q11EdgeS001G005082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G005082F00AtanReduced = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14534131793647309951581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14534131793647309951580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 14534131793647309951581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11336170884447309951580 rfl
  have hBridge13 : q11EdgeS001G005082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082F00AtanIndex]
theorem q11EdgeS001G005082F00AtanRatio_exact : (q11EdgeS001G005082F00AtanReduced - (q11EdgeS001G005082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082F00AtanReduced * ((q11EdgeS001G005082F00AtanIndex : Rat) / 4)) = q11EdgeS001G005082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G005082F00AtanReduced = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 14534131793647309951581) * (14534131793647309951581 : Int) = (399745113650000000000 : Int) * 14534131793647309951581 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082F00AtanReduced - ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (14534131793647309951581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14534131793647309951581 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082F00AtanReduced * ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082F00AtanReduced * ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (14534131793647309951581 : Int) = (399745113650000000000 : Int) * 14534131793647309951581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F00AtanReduced - ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F00AtanReduced * ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (14534131793647309951581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082F00AtanRatio = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hInt35 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14534131793647309951581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 14534131793647309951581 = (399745113650000000000 : Int) * 14534131793647309951581 := rfl
  have hBridge38 : ((q11EdgeS001G005082F00AtanReduced - ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082F00AtanReduced * ((q11EdgeS001G005082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082F00AtanDown_exact : rdn q11EdgeS001G005082F00AtanRatio = q11EdgeS001G005082F00AtanDown := by
  have hBridge1 : q11EdgeS001G005082F00AtanRatio = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hInt2 : 0 < (14534131793647309951581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30240843198 : Int) * 14534131793647309951581 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14058823982134006803962 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((30240843198 : Int)+1) * 14534131793647309951581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475307811513303147618 rfl
  have hBridge5 : (rdn q11EdgeS001G005082F00AtanRatio) = N3.frac (30240843198) 1099511627776 := root129_rdn_cert (30240843198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30240843198 : Int) * 549755813888 = (15120421599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082F00AtanRatio) = q11EdgeS001G005082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082F00AtanUp_exact : rup q11EdgeS001G005082F00AtanRatio = q11EdgeS001G005082F00AtanUp := by
  have hBridge1 : q11EdgeS001G005082F00AtanRatio = N3.frac (399745113650000000000) (14534131793647309951581) := rfl
  have hInt2 : 0 < (14534131793647309951581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30240843199 : Int)-1) * 14534131793647309951581 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14058823982134006803961 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (30240843199 : Int) * 14534131793647309951581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 475307811513303147619 rfl
  have hBridge5 : (rup q11EdgeS001G005082F00AtanRatio) = N3.frac (30240843199) 1099511627776 := root129_rup_cert (30240843199 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082F00AtanUp = N3.frac (30240843199) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30240843199 : Int) * 1099511627776 = (30240843199 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082F00AtanRatio) = q11EdgeS001G005082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082F00AtanH0 : Rat := ((970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G005082F00AtanH1 : Rat := ((3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G005082F00AtanH2 : Rat := ((2124589947534676449036583381153990335508714913047760429691614907913766813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G005082F00AtanH3 : Rat := ((1004191567076507844722621635779696832313954670471 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G005082F00AtanH4 : Rat := ((3322488359596246678990775 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G005082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082F00AtanP1 : Rat := ((228627149331505716801 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G005082F00AtanP2 : Rat := ((52270373411450614928724100969744813673601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G005082F00AtanP3 : Rat := ((11950426467553285650669897215459806624071166864468285555870401 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G005082F00AtanP4 : Rat := ((2732191936572483396099162868781646274796702787044213639798568615047121016964307201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G005082F00AtanP5 : Rat := ((624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G005082F00AtanP6 : Rat := ((142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G005082F00AtanH6_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 6 0 = q11EdgeS001G005082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082F00AtanH5_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 5 1 = q11EdgeS001G005082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-228627149331505716801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH6)) = q11EdgeS001G005082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 5 0 q11EdgeS001G005082F00AtanH6 q11EdgeS001G005082F00AtanH5 q11EdgeS001G005082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_68b0ded8b0e4a75f : q11EdgeS001G005082F00AtanH4 = N3.frac (3322488359596246678990775) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanH4_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 4 2 = q11EdgeS001G005082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH4 = N3.frac (3322488359596246678990775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68b0ded8b0e4a75f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-228627149331505716801 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-228627149331505716801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH5) = N3.frac (-228627149331505716801) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-228627149331505716801 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322488359596246678990775 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH5)) = N3.frac (3322488359596246678990775) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322488359596246678990775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322488359596246678990775 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH5)) = q11EdgeS001G005082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 4 1 q11EdgeS001G005082F00AtanH5 q11EdgeS001G005082F00AtanH4 q11EdgeS001G005082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dc161bf053aba438 : q11EdgeS001G005082F00AtanH3 = N3.frac (1004191567076507844722621635779696832313954670471) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanH3_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 3 3 = q11EdgeS001G005082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH3 = N3.frac (1004191567076507844722621635779696832313954670471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc161bf053aba438
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH4 = N3.frac (3322488359596246678990775) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_68b0ded8b0e4a75f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-228627149331505716801 : Int) * (3322488359596246678990775 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-84401226926844506058812387535391957071278975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH4) = N3.frac (-84401226926844506058812387535391957071278975) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-84401226926844506058812387535391957071278975 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004191567076507844722621635779696832313954670471 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH4)) = N3.frac (1004191567076507844722621635779696832313954670471) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004191567076507844722621635779696832313954670471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004191567076507844722621635779696832313954670471 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH4)) = q11EdgeS001G005082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 3 2 q11EdgeS001G005082F00AtanH4 q11EdgeS001G005082F00AtanH3 q11EdgeS001G005082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3dd32d6785ce5b58 : q11EdgeS001G005082F00AtanH2 = N3.frac (2124589947534676449036583381153990335508714913047760429691614907913766813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanH2_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 2 4 = q11EdgeS001G005082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH2 = N3.frac (2124589947534676449036583381153990335508714913047760429691614907913766813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd32d6785ce5b58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH3 = N3.frac (1004191567076507844722621635779696832313954670471) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc161bf053aba438
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-228627149331505716801 : Int) * (1004191567076507844722621635779696832313954670471 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-229585455363439498664284885466700769245330076143725859688510603283271 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH3) = N3.frac (-229585455363439498664284885466700769245330076143725859688510603283271) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-229585455363439498664284885466700769245330076143725859688510603283271 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124589947534676449036583381153990335508714913047760429691614907913766813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH3)) = N3.frac (2124589947534676449036583381153990335508714913047760429691614907913766813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124589947534676449036583381153990335508714913047760429691614907913766813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124589947534676449036583381153990335508714913047760429691614907913766813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH3)) = q11EdgeS001G005082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 2 3 q11EdgeS001G005082F00AtanH3 q11EdgeS001G005082F00AtanH2 q11EdgeS001G005082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad320b9c0112295a : q11EdgeS001G005082F00AtanH1 = N3.frac (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanH1_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 1 5 = q11EdgeS001G005082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH1 = N3.frac (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad320b9c0112295a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH2 = N3.frac (2124589947534676449036583381153990335508714913047760429691614907913766813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3dd32d6785ce5b58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-228627149331505716801 : Int) * (2124589947534676449036583381153990335508714913047760429691614907913766813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-485738943203226368646359754175503060022368715958135388107665074394864607734217011839530325213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH2) = N3.frac (-485738943203226368646359754175503060022368715958135388107665074394864607734217011839530325213) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-485738943203226368646359754175503060022368715958135388107665074394864607734217011839530325213 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH2)) = N3.frac (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH2)) = q11EdgeS001G005082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 1 4 q11EdgeS001G005082F00AtanH2 q11EdgeS001G005082F00AtanH1 q11EdgeS001G005082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_19f502459408c3a0 : q11EdgeS001G005082F00AtanH0 = N3.frac (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanH0_exact : hsum (-q11EdgeS001G005082F00AtanDown ^ 2) 0 6 = q11EdgeS001G005082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge8 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (-228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082F00AtanH0 = N3.frac (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19f502459408c3a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082F00AtanH1 = N3.frac (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ad320b9c0112295a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-228627149331505716801 : Int) * (3210867036410821499495949033531526475671656491927560423638845047790700540651588801147451735081321 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-244697125805702030211911904029761514769153517535327142485757445778263721879185544692437667976878647372171158710324707 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH1) = N3.frac (-244697125805702030211911904029761514769153517535327142485757445778263721879185544692437667976878647372171158710324707) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-244697125805702030211911904029761514769153517535327142485757445778263721879185544692437667976878647372171158710324707 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH1)) = N3.frac (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082F00AtanDown ^ 2)) * q11EdgeS001G005082F00AtanH1)) = q11EdgeS001G005082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082F00AtanDown ^ 2) 0 5 q11EdgeS001G005082F00AtanH1 q11EdgeS001G005082F00AtanH0 q11EdgeS001G005082F00AtanH1_exact hBridge33
theorem q11EdgeS001G005082F00AtanP0_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3120afd7c83bea3f : q11EdgeS001G005082F00AtanP1 = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP1_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP1 = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3120afd7c83bea3f
  have hBridge2 : q11EdgeS001G005082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP0 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228627149331505716801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (228627149331505716801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP0 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 0 q11EdgeS001G005082F00AtanP0 q11EdgeS001G005082F00AtanP1 q11EdgeS001G005082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4199160012a54ac6 : q11EdgeS001G005082F00AtanP2 = N3.frac (52270373411450614928724100969744813673601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP2_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP2 = N3.frac (52270373411450614928724100969744813673601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4199160012a54ac6
  have hBridge2 : q11EdgeS001G005082F00AtanP1 = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3120afd7c83bea3f
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228627149331505716801 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (52270373411450614928724100969744813673601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP1 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (52270373411450614928724100969744813673601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52270373411450614928724100969744813673601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (52270373411450614928724100969744813673601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP1 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 1 q11EdgeS001G005082F00AtanP1 q11EdgeS001G005082F00AtanP2 q11EdgeS001G005082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_054bef6992e50534 : q11EdgeS001G005082F00AtanP3 = N3.frac (11950426467553285650669897215459806624071166864468285555870401) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP3_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP3 = N3.frac (11950426467553285650669897215459806624071166864468285555870401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_054bef6992e50534
  have hBridge2 : q11EdgeS001G005082F00AtanP2 = N3.frac (52270373411450614928724100969744813673601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4199160012a54ac6
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52270373411450614928724100969744813673601 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11950426467553285650669897215459806624071166864468285555870401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP2 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (11950426467553285650669897215459806624071166864468285555870401) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11950426467553285650669897215459806624071166864468285555870401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11950426467553285650669897215459806624071166864468285555870401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP2 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 2 q11EdgeS001G005082F00AtanP2 q11EdgeS001G005082F00AtanP3 q11EdgeS001G005082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_999bc2ae762668c8 : q11EdgeS001G005082F00AtanP4 = N3.frac (2732191936572483396099162868781646274796702787044213639798568615047121016964307201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP4_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP4 = N3.frac (2732191936572483396099162868781646274796702787044213639798568615047121016964307201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_999bc2ae762668c8
  have hBridge2 : q11EdgeS001G005082F00AtanP3 = N3.frac (11950426467553285650669897215459806624071166864468285555870401) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_054bef6992e50534
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11950426467553285650669897215459806624071166864468285555870401 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2732191936572483396099162868781646274796702787044213639798568615047121016964307201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP3 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (2732191936572483396099162868781646274796702787044213639798568615047121016964307201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2732191936572483396099162868781646274796702787044213639798568615047121016964307201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2732191936572483396099162868781646274796702787044213639798568615047121016964307201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP3 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 3 q11EdgeS001G005082F00AtanP3 q11EdgeS001G005082F00AtanP4 q11EdgeS001G005082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9b5ccfca883ec71 : q11EdgeS001G005082F00AtanP5 = N3.frac (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP5_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP5 = N3.frac (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9b5ccfca883ec71
  have hBridge2 : q11EdgeS001G005082F00AtanP4 = N3.frac (2732191936572483396099162868781646274796702787044213639798568615047121016964307201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_999bc2ae762668c8
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2732191936572483396099162868781646274796702787044213639798568615047121016964307201 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP4 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP4 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 4 q11EdgeS001G005082F00AtanP4 q11EdgeS001G005082F00AtanP5 q11EdgeS001G005082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ba34f2ecc2ef8bd4 : q11EdgeS001G005082F00AtanP6 = N3.frac (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanP6_exact : (q11EdgeS001G005082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G005082F00AtanP6 = N3.frac (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba34f2ecc2ef8bd4
  have hBridge2 : q11EdgeS001G005082F00AtanP5 = N3.frac (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c9b5ccfca883ec71
  have hBridge3 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15120421599 : Int) * (15120421599 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (228627149331505716801 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082F00AtanDown ^ 2) = (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanDown) := pow_two q11EdgeS001G005082F00AtanDown
  have hBridge10 : (q11EdgeS001G005082F00AtanDown ^ 2) = N3.frac (228627149331505716801) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (624653253885092957071362763292732685424743866681585079384506175479907488751507877244944688699870984001 : Int) * (228627149331505716801 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082F00AtanP5 * (q11EdgeS001G005082F00AtanDown ^ 2)) = N3.frac (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082F00AtanP5 * (q11EdgeS001G005082F00AtanDown ^ 2)) = q11EdgeS001G005082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082F00AtanDown ^ 2) 5 q11EdgeS001G005082F00AtanP5 q11EdgeS001G005082F00AtanP6 q11EdgeS001G005082F00AtanP5_exact hBridge19
def q11EdgeS001G005082F00AtanSeries : QI := ⟨((57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Rat) / (5005 * 2 ^ 507)), ((57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G005082F00AtanShifted : QI := ⟨((57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Rat) / (5005 * 2 ^ 507)), ((57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G005082F00AtanPositive : QI := ⟨((61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G005082F00AtanValue : QI := ⟨((212109450611 : Rat) / 137438953472), ((848437802445 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_d9e982b53ab9d5e4 : q11EdgeS001G005082F00AtanSeries.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39067fec3cc340c5 : q11EdgeS001G005082F00AtanSeries.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanSeries_exact : atser q11EdgeS001G005082F00AtanRatio = q11EdgeS001G005082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082F00AtanRatio q11EdgeS001G005082F00AtanDown q11EdgeS001G005082F00AtanUp q11EdgeS001G005082F00AtanH0 q11EdgeS001G005082F00AtanP6 q11EdgeS001G005082F00AtanSeries
    q11EdgeS001G005082F00AtanDown_exact q11EdgeS001G005082F00AtanUp_exact q11EdgeS001G005082F00AtanH0_exact q11EdgeS001G005082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00AtanDown = N3.frac (15120421599) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082F00AtanUp = N3.frac (30240843199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082F00AtanH0 = N3.frac (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_19f502459408c3a0
  have hBridge7 : q11EdgeS001G005082F00AtanP6 = N3.frac (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ba34f2ecc2ef8bd4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15120421599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15120421599 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (15120421599 : Int) * (970620735553354265760343636163508882642395622106733278755760192034836320727812083920555082852387442742103142522449621533 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (14676194734298205056901486073908917204734434957605691751430684253307926864362501233725561674830473617954072142882222599816948691267 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) = N3.frac (14676194734298205056901486073908917204734434957605691751430684253307926864362501233725561674830473617954072142882222599816948691267) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15120421599 : Int) * (142812692756398101056459836938838160843030484170458248166725564641092163532884637657290142255827325821021778456472707900801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) = N3.frac (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat)) = N3.frac (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((14676194734298205056901486073908917204734434957605691751430684253307926864362501233725561674830473617954072142882222599816948691267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) - ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat))) = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((14676194734298205056901486073908917204734434957605691751430684253307926864362501233725561674830473617954072142882222599816948691267 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2159388124165192692656680036926026569176394181466424493307859380704640632432269022008578626774794080958588107222642813897289389800799 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57662899930952427787874922197614950119402530882904325593819016961895300714073288094967804494156633993760218724025176919929548990451525375914696458075343839 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) + ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat))) = N3.frac (57662899930952427787874922197614950119402530882904325593819016961895300714073288094967804494156633993760218724025176919929548990451525375914696458075343839) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30240843199 : Int) * 549755813888 - (15120421599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G005082F00AtanUp - q11EdgeS001G005082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((57662899930952427787874922197614950119402530882904325593819016961895300714073288094967804494156633993760218724025176919929548990451525375914696458075343839 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) + ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F00AtanUp - q11EdgeS001G005082F00AtanDown)) = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082F00AtanSeries.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9e982b53ab9d5e4
  have hBridge52 : q11EdgeS001G005082F00AtanSeries.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39067fec3cc340c5
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) - ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat))) = q11EdgeS001G005082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanH0) + ((q11EdgeS001G005082F00AtanDown * q11EdgeS001G005082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G005082F00AtanUp - q11EdgeS001G005082F00AtanDown)) = q11EdgeS001G005082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dd26a79d6a656ece : q11EdgeS001G005082F00AtanShifted.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b5d62591614e5067 : q11EdgeS001G005082F00AtanShifted.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanShifted_exact : atanS q11EdgeS001G005082F00AtanReduced = q11EdgeS001G005082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082F00AtanReduced q11EdgeS001G005082F00AtanRatio q11EdgeS001G005082F00AtanIndex q11EdgeS001G005082F00AtanSeries q11EdgeS001G005082F00AtanShifted
    q11EdgeS001G005082F00AtanIndex_exact q11EdgeS001G005082F00AtanRatio_exact q11EdgeS001G005082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00AtanSeries.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d9e982b53ab9d5e4
  have hBridge5 : q11EdgeS001G005082F00AtanSeries.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39067fec3cc340c5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082F00AtanSeries.lo) = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082F00AtanSeries.hi) = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082F00AtanShifted.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd26a79d6a656ece
  have hBridge17 : q11EdgeS001G005082F00AtanShifted.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5d62591614e5067
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082F00AtanSeries.lo) = q11EdgeS001G005082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082F00AtanSeries.hi) = q11EdgeS001G005082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_18e5286c6e6bef97 : q11EdgeS001G005082F00AtanPositive.lo = N3.frac (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8a42ecd641076cb : q11EdgeS001G005082F00AtanPositive.hi = N3.frac (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G005082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082F00AtanPositive_exact : atanP q11EdgeS001G005082F00AtanMagnitude = q11EdgeS001G005082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082F00AtanMagnitude q11EdgeS001G005082F00AtanReduced q11EdgeS001G005082F00AtanShifted q11EdgeS001G005082F00AtanPositive
    q11EdgeS001G005082F00AtanReduced_exact q11EdgeS001G005082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00AtanMagnitude = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (14534131793647309951581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14134386679997309951580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082F00AtanShifted.lo = N3.frac (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd26a79d6a656ece
  have hBridge24 : q11EdgeS001G005082F00AtanShifted.hi = N3.frac (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5d62591614e5067
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (57662899932859697257397815400503731141755411420046871211987740180895554691481123245455222332132968472011290173690085829873718930343092406954105377503808479 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F00AtanShifted.hi) = N3.frac (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (57662899930952427786212193342007751746056887254471285135553193442166153854226236371825231207183786846813613181408585477591436147890090409213783627928728609 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F00AtanShifted.lo) = N3.frac (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082F00AtanPositive.lo = N3.frac (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18e5286c6e6bef97
  have hBridge46 : q11EdgeS001G005082F00AtanPositive.hi = N3.frac (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8a42ecd641076cb
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082F00AtanShifted.hi) = q11EdgeS001G005082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082F00AtanShifted.lo) = q11EdgeS001G005082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082F00AtanValue_exact : atanI q11EdgeS001G005082F00AtanArgument = q11EdgeS001G005082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082F00AtanArgument q11EdgeS001G005082F00AtanMagnitude q11EdgeS001G005082F00AtanPositive q11EdgeS001G005082F00AtanValue
    q11EdgeS001G005082F00AtanMagnitude_exact q11EdgeS001G005082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00AtanArgument = N3.frac (14534131793647309951581) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (14534131793647309951581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534131793647309951581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082F00AtanPositive.lo = N3.frac (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18e5286c6e6bef97
  have hBridge10 : q11EdgeS001G005082F00AtanPositive.hi = N3.frac (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d8a42ecd641076cb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696875604888 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9391128927980046060684255527034978999017837394048065865326380473692867319911535963131668033351625371833796745943698552009154492903622277613566034294451749133473697234944 rfl
  have hInt13 : (61729412742262307898306993919082591681149536342731993258133934267919095283366495781220157648863599763774542757064058914981905461237948206707648976082468779230458359733469 : Int) * 1099511627776 < ((1696875604888 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30607210897508699201561873458858902243277800888289676496401825818595095695238356974345790003980284556242833757128660225825641329879962664358868732758348250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G005082F00AtanPositive.lo) = N3.frac (1696875604888) 1099511627776 := root129_rdn_cert (1696875604888 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696875604890 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9391129182743196159931418747920857661749101560953500659986937301635962997461793752942190094075132850596208815799034238535053970416241232896833797148423023354471207927807 rfl
  have hInt17 : (61729412742298686176689694779176831889464904487767808529145570897798370528478490825621622624251032532775545407363509532742907105545092417851086294230945569868970435912483 : Int) * 1099511627776 ≤ (1696875604890 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30607210642745549102314710237973023580546536721384241701741268990652000017688099184535267943256777077480421687273324539299741852367343709075600969904376976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G005082F00AtanPositive.hi) = N3.frac (1696875604890) 1099511627776 := root129_rup_cert (1696875604890 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082F00AtanValue.lo = N3.frac (212109450611) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G005082F00AtanValue.hi = N3.frac (848437802445) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696875604888 : Int) * 137438953472 = (212109450611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082F00AtanPositive.lo) = q11EdgeS001G005082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696875604890 : Int) * 549755813888 = (848437802445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082F00AtanPositive.hi) = q11EdgeS001G005082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082F00 : EV := ⟨⟨((173445849185 : Rat) / 549755813888), ((173445849187 : Rat) / 549755813888)⟩, ⟨((146540415851 : Rat) / 137438953472), ((1172323326809 : Rat) / 1099511627776)⟩, ⟨((212109450611 : Rat) / 137438953472), ((848437802445 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G005082F00AtU_exact : edge q11EdgeS001G005082F00U q11EdgeS001G005082Y = q11EdgeS001G005082F00 := by
  refine q11Edge082_exact q11EdgeS001G005082F00U q11EdgeS001G005082Y q11EdgeS001G005082F00LogArgument q11EdgeS001G005082F00AtanArgument q11EdgeS001G005082F00LogValue q11EdgeS001G005082F00AtanValue q11EdgeS001G005082F00
    q11EdgeS001G005082F00LogArgument_exact q11EdgeS001G005082F00AtanArgument_exact q11EdgeS001G005082F00LogValue_exact q11EdgeS001G005082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082F00U = N3.frac (14534131793647309951581) (5006094321461720845000) := rfl
  have hBridge5 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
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
  have hInt17 : 0 < (5006094321461720845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5006094321461720844999 rfl
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (14534131793647309951581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534131793647309951581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082F00LogValue.lo = N3.frac (146540415851) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G005082F00LogValue.hi = N3.frac (1172323326809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (146540415851 : Int) * (137438953472 : Int) = (146540415851 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) = N3.frac (146540415851) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1172323326809 : Int) * (1099511627776 : Int) = (1172323326809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) = N3.frac (1172323326809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082F00AtanValue.lo = N3.frac (212109450611) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G005082F00AtanValue.hi = N3.frac (848437802445) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((146540415851 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (9101462379 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) - (1 : Rat)) = N3.frac (9101462379) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688032364523820862245007523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534131793647309951581 : Int) * (9101462379 : Int) * (688032364523820862245007523840000 : Int) = (132281853731308782718866783071199 : Int) * 5006094321461720845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) - (1 : Rat))) = N3.frac (132281853731308782718866783071199) (688032364523820862245007523840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (212109450611 : Int) * (1075050569568470097257824256 : Int) = (132483931938645713968984375 : Int) * 1001218864292344169 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.lo) = N3.frac (132483931938645713968984375) (1075050569568470097257824256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688032364523820862245007523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075050569568470097257824256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688032364523820862245007523840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((132281853731308782718866783071199 : Int) * 1075050569568470097257824256 + (132483931938645713968984375 : Int) * 688032364523820862245007523840000) * (688032364523820862245007523840000 : Int) = (217071570172042039659016783071199 : Int) * 688032364523820862245007523840000 * 1075050569568470097257824256 := rfl
  have hBridge57 : ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.lo)) = N3.frac (217071570172042039659016783071199) (688032364523820862245007523840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1172323326809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (72811699033 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) - (1 : Rat)) = N3.frac (72811699033) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534131793647309951581 : Int) * (72811699033 : Int) * (5504258916190566897960060190720000 : Int) = (1058254829865004393544581574521173 : Int) * 5006094321461720845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) - (1 : Rat))) = N3.frac (1058254829865004393544581574521173) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (848437802445 : Int) * (4300202278273880389031297024 : Int) = (529935727755207457616015625 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.hi) = N3.frac (529935727755207457616015625) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5504258916190566897960060190720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1058254829865004393544581574521173 : Int) * 4300202278273880389031297024 + (529935727755207457616015625 : Int) * 5504258916190566897960060190720000) * (5504258916190566897960060190720000 : Int) = (1736572561391669939293081574521173 : Int) * 5504258916190566897960060190720000 * 4300202278273880389031297024 := rfl
  have hBridge77 : ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.hi)) = N3.frac (1736572561391669939293081574521173) (5504258916190566897960060190720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688032364523820862245007523840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (346891698370 : Int) * 688032364523820862245007523840000 ≤ (217071570172042039659016783071199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558996165580220152031228853223424 rfl
  have hInt80 : (217071570172042039659016783071199 : Int) * 1099511627776 < ((346891698370 : Int)+1) * 688032364523820862245007523840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129036198943600710213778670616575 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.lo))) = N3.frac (346891698370) 1099511627776 := root129_rdn_cert (346891698370 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5504258916190566897960060190720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((346891698374 : Int)-1) * 5504258916190566897960060190720000 < (1736572561391669939293081574521173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818688284023756056760879308341247 rfl
  have hInt84 : (1736572561391669939293081574521173 : Int) * 1099511627776 ≤ (346891698374 : Int) * 5504258916190566897960060190720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685570632166810841199180882378752 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.hi))) = N3.frac (346891698374) 1099511627776 := root129_rup_cert (346891698374 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082F00.g.lo = N3.frac (173445849185) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (346891698370 : Int) * 549755813888 = (173445849185 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.lo))) = q11EdgeS001G005082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082F00.g.hi = N3.frac (173445849187) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (346891698374 : Int) * 549755813888 = (173445849187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082F00AtanValue.hi))) = q11EdgeS001G005082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082F00.l.lo = N3.frac (146540415851) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (146540415851 : Int) * 137438953472 = (146540415851 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.lo) = q11EdgeS001G005082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082F00.l.hi = N3.frac (1172323326809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1172323326809 : Int) * 1099511627776 = (1172323326809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082F00LogValue.hi) = q11EdgeS001G005082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082F00.a.lo = N3.frac (212109450611) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212109450611 : Int) * 137438953472 = (212109450611 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G005082F00AtanValue.lo = q11EdgeS001G005082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082F00.a.hi = N3.frac (848437802445) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (848437802445 : Int) * 549755813888 = (848437802445 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G005082F00AtanValue.hi = q11EdgeS001G005082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082F00_exact : edge (q11EdgeS001G005082X + frequencyEdge 0) q11EdgeS001G005082Y = q11EdgeS001G005082F00 := by
  rw [q11EdgeS001G005082F00U_exact]
  exact q11EdgeS001G005082F00AtU_exact

end Li2Lean.P0.Q11Data
end
