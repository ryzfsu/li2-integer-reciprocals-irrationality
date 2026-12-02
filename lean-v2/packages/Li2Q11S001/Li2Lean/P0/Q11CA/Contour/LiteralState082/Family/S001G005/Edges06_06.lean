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
def q11EdgeS001G005082P06U : Rat := ((7024990311454728684081 : Rat) / 5006094321461720845000)
def q11EdgeS001G005082P06LogArgument : Rat := ((49510285031919857337134888054508037902814561 : Rat) / 25060980355371287241296828628707514025000000)
def q11EdgeS001G005082P06AtanArgument : Rat := ((7024990311454728684081 : Rat) / 399745113650000000000)
theorem q11EdgeS001G005082P06U_exact : q11EdgeS001G005082X - pinnedEdge 6 = q11EdgeS001G005082P06U := by
  have hBridge1 : q11EdgeS001G005082X = N3.frac (12031084632916449529081) (5006094321461720845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031084632916449529081 : Int) * 32 - (32 : Int) * 5006094321461720845000) * (5006094321461720845000 : Int) = (7024990311454728684081 : Int) * 5006094321461720845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G005082X - pinnedEdge 6) = N3.frac (7024990311454728684081) (5006094321461720845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G005082P06U = N3.frac (7024990311454728684081) (5006094321461720845000) := rfl
  have hInt9 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7024990311454728684081 : Int) * 5006094321461720845000 = (7024990311454728684081 : Int) * 5006094321461720845000 := rfl
  have hBridge12 : (q11EdgeS001G005082X - pinnedEdge 6) = q11EdgeS001G005082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G005082P06LogArgument_exact : q11EdgeS001G005082P06U ^ 2 + q11EdgeS001G005082Y ^ 2 = q11EdgeS001G005082P06LogArgument := by
  have hBridge1 : q11EdgeS001G005082P06U = N3.frac (7024990311454728684081) (5006094321461720845000) := rfl
  have hInt2 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7024990311454728684081 : Int) * (7024990311454728684081 : Int) * (25060980355371287241296828628707514025000000 : Int) = (49350488876032805920812388054508037902814561 : Int) * 5006094321461720845000 * 5006094321461720845000 := rfl
  have hBridge6 : (q11EdgeS001G005082P06U * q11EdgeS001G005082P06U) = N3.frac (49350488876032805920812388054508037902814561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06U ^ 2) = (q11EdgeS001G005082P06U * q11EdgeS001G005082P06U) := pow_two q11EdgeS001G005082P06U
  have hBridge8 : (q11EdgeS001G005082P06U ^ 2) = N3.frac (49350488876032805920812388054508037902814561) (25060980355371287241296828628707514025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49350488876032805920812388054508037902814561 : Int) * 1002439214214851489651873145148300561 + (6391846235482056652900000000000000 : Int) * 25060980355371287241296828628707514025000000) * (25060980355371287241296828628707514025000000 : Int) = (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 * 1002439214214851489651873145148300561 := rfl
  have hBridge21 : ((q11EdgeS001G005082P06U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G005082P06LogArgument = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := rfl
  have hInt23 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 = (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 := rfl
  have hBridge26 : ((q11EdgeS001G005082P06U ^ 2) + (q11EdgeS001G005082Y ^ 2)) = q11EdgeS001G005082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G005082P06AtanArgument_exact : q11EdgeS001G005082P06U / q11EdgeS001G005082Y = q11EdgeS001G005082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G005082P06U = N3.frac (7024990311454728684081) (5006094321461720845000) := rfl
  have hBridge2 : q11EdgeS001G005082Y = N3.frac (79949022730000000) (1001218864292344169) := rfl
  have hInt3 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79949022730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7024990311454728684081 : Int) * 1001218864292344169 * (399745113650000000000 : Int) = (7024990311454728684081 : Int) * 5006094321461720845000 * (79949022730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G005082P06U / q11EdgeS001G005082Y) = N3.frac (7024990311454728684081) (399745113650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G005082P06AtanArgument = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hInt10 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7024990311454728684081 : Int) * 399745113650000000000 = (7024990311454728684081 : Int) * 399745113650000000000 := rfl
  have hBridge13 : (q11EdgeS001G005082P06U / q11EdgeS001G005082Y) = q11EdgeS001G005082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G005082P06LogK : Int := 1
def q11EdgeS001G005082P06LogDown : Rat := ((543046733559 : Rat) / 549755813888)
def q11EdgeS001G005082P06LogUp : Rat := ((1086093467119 : Rat) / 1099511627776)
def q11EdgeS001G005082P06LogY : Rat := ((-6709080329 : Rat) / 1092802547447)
theorem q11EdgeS001G005082P06LogK_exact : logRed q11EdgeS001G005082P06LogArgument = q11EdgeS001G005082P06LogK := by
  have hBridge1 : q11EdgeS001G005082P06LogArgument = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := rfl
  have hInt2 : (25060980355371287241296828628707514025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9847810844379912275111181321140903237723041 : Int) * 49510285031919857337134888054508037902814561 + (-19455261323852441603568209449579623279245556 : Int) * 25060980355371287241296828628707514025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G005082P06LogArgument.num = (49510285031919857337134888054508037902814561 : Int) ∧ q11EdgeS001G005082P06LogArgument.den = (25060980355371287241296828628707514025000000 : Nat) := N3.canonical hInt2 (9847810844379912275111181321140903237723041) (-19455261323852441603568209449579623279245556) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49510285031919857337134888054508037902814561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49510285031919857337134888054508037902814561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49510285031919857337134888054508037902814561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25060980355371287241296828628707514025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25060980355371287241296828628707514025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25060980355371287241296828628707514025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49510285031919857337134888054508037902814561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G005082P06LogArgument / pow2z (1 : Int)) = N3.frac (49510285031919857337134888054508037902814561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50121960710742574482593657257415028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50121960710742574482593657257415028049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49510285031919857337134888054508037902814561 : Int) * 3 ≤ (4 : Int) * 50121960710742574482593657257415028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51956987747210725918969964866135998491556317 rfl
  have hBridge42 : (q11EdgeS001G005082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50121960710742574482593657257415028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50121960710742574482593657257415028049999999 rfl
  have hInt45 : (2 : Int) * 50121960710742574482593657257415028050000000 ≤ (49510285031919857337134888054508037902814561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48286933674274423046217349648694057608443683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G005082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G005082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G005082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49510285031919857337134888054508037902814561 : Int) - (Nat.log2 25060980355371287241296828628707514025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G005082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G005082P06LogDown_exact : rdn (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK) = q11EdgeS001G005082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogArgument = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49510285031919857337134888054508037902814561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK) = N3.frac (49510285031919857337134888054508037902814561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50121960710742574482593657257415028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086093467118 : Int) * 50121960710742574482593657257415028050000000 ≤ (49510285031919857337134888054508037902814561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17352230957377425030019740297820597084846336 rfl
  have hInt18 : (49510285031919857337134888054508037902814561 : Int) * 1099511627776 < ((1086093467118 : Int)+1) * 50121960710742574482593657257415028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32769729753365149452573916959594430965153663 rfl
  have hBridge19 : (rdn (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK)) = N3.frac (1086093467118) 1099511627776 := root129_rdn_cert (1086093467118 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P06LogDown = N3.frac (543046733559) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086093467118 : Int) * 549755813888 = (543046733559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK)) = q11EdgeS001G005082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P06LogUp_exact : rup (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK) = q11EdgeS001G005082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G005082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G005082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G005082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogArgument = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := rfl
  have hInt10 : (25060980355371287241296828628707514025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50121960710742574482593657257415028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49510285031919857337134888054508037902814561 : Int) * 1 * (50121960710742574482593657257415028050000000 : Int) = (49510285031919857337134888054508037902814561 : Int) * 25060980355371287241296828628707514025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK) = N3.frac (49510285031919857337134888054508037902814561) (50121960710742574482593657257415028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50121960710742574482593657257415028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086093467119 : Int)-1) * 50121960710742574482593657257415028050000000 < (49510285031919857337134888054508037902814561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17352230957377425030019740297820597084846335 rfl
  have hInt18 : (49510285031919857337134888054508037902814561 : Int) * 1099511627776 ≤ (1086093467119 : Int) * 50121960710742574482593657257415028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32769729753365149452573916959594430965153664 rfl
  have hBridge19 : (rup (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK)) = N3.frac (1086093467119) 1099511627776 := root129_rup_cert (1086093467119 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G005082P06LogUp = N3.frac (1086093467119) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086093467119 : Int) * 1099511627776 = (1086093467119 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G005082P06LogArgument / pow2z q11EdgeS001G005082P06LogK)) = q11EdgeS001G005082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G005082P06LogY_exact : logCoordinate q11EdgeS001G005082P06LogDown = q11EdgeS001G005082P06LogY := by
  have hBridge1 : q11EdgeS001G005082P06LogDown = N3.frac (543046733559) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((543046733559 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-6709080329 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G005082P06LogDown - (1 : Rat)) = N3.frac (-6709080329) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((543046733559 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1092802547447 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G005082P06LogDown + (1 : Rat)) = N3.frac (1092802547447) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-6709080329 : Int) * 549755813888 * (1092802547447 : Int) = (-6709080329 : Int) * 549755813888 * (1092802547447 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G005082P06LogDown - (1 : Rat)) / (q11EdgeS001G005082P06LogDown + (1 : Rat))) = N3.frac (-6709080329) (1092802547447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G005082P06LogDown = ((q11EdgeS001G005082P06LogDown - (1 : Rat)) / (q11EdgeS001G005082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G005082P06LogDown = N3.frac (-6709080329) (1092802547447) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt23 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-6709080329 : Int) * 1092802547447 = (-6709080329 : Int) * 1092802547447 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G005082P06LogDown = q11EdgeS001G005082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G005082P06LogH0 : Rat := ((1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396 : Rat) / 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255)
def q11EdgeS001G005082P06LogH1 : Rat := ((335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901 : Rat) / 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695)
def q11EdgeS001G005082P06LogH2 : Rat := ((168615338770247587745081440710153195682132397514143168094847690385989307296 : Rat) / 843053996108278266046129475902919122676925071721104080939628620596315033855)
def q11EdgeS001G005082P06LogH3 : Rat := ((141193505642332548399737298566650904467599893760335 : Rat) / 988325565290631085981333577789570259491450411013333)
def q11EdgeS001G005082P06LogH4 : Rat := ((13136796590602928321130068 : Rat) / 118227523362958615935563091)
def q11EdgeS001G005082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P06LogP1 : Rat := ((45011758860974748241 : Rat) / 1194217407706652686217809)
def q11EdgeS001G005082P06LogP2 : Rat := ((2026058435758538765147152464653332594081 : Rat) / 1426155216869597526668591021341371225817388760481)
def q11EdgeS001G005082P06LogP3 : Rat := ((91196453748607044979184646316687979191231885928528421761521 : Rat) / 1703139386077329830396221163440240651872575902466876931191168930497606129)
def q11EdgeS001G005082P06LogP4 : Rat := ((4104912785108336952377125592714814628827826212420446398417905409656608716234561 : Rat) / 2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361)
def q11EdgeS001G005082P06LogP5 : Rat := ((184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201 : Rat) / 2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049)
def q11EdgeS001G005082P06LogP6 : Rat := ((8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441 : Rat) / 2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641)
theorem q11EdgeS001G005082P06LogH6_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 6 0 = q11EdgeS001G005082P06LogH6 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G005082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G005082P06LogH5_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 5 1 = q11EdgeS001G005082P06LogH5 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1194217407706652686217809 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH6)) = q11EdgeS001G005082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 5 0 q11EdgeS001G005082P06LogH6 q11EdgeS001G005082P06LogH5 q11EdgeS001G005082P06LogH6_exact hBridge32
theorem q11EdgeS001G005082P06LogH4_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 4 2 = q11EdgeS001G005082P06LogH4 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH4 = N3.frac (13136796590602928321130068) (118227523362958615935563091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13136391484773179548395899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (1 : Int) * (13136391484773179548395899 : Int) = (45011758860974748241 : Int) * 1194217407706652686217809 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH5) = N3.frac (45011758860974748241) (13136391484773179548395899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13136391484773179548395899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118227523362958615935563091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13136391484773179548395899 + (45011758860974748241 : Int) * 9) * (118227523362958615935563091 : Int) = (13136796590602928321130068 : Int) * 9 * 13136391484773179548395899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH5)) = N3.frac (13136796590602928321130068) (118227523362958615935563091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118227523362958615935563091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118227523362958615935563091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13136796590602928321130068 : Int) * 118227523362958615935563091 = (13136796590602928321130068 : Int) * 118227523362958615935563091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH5)) = q11EdgeS001G005082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 4 1 q11EdgeS001G005082P06LogH5 q11EdgeS001G005082P06LogH4 q11EdgeS001G005082P06LogH5_exact hBridge32
theorem q11EdgeS001G005082P06LogH3_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 3 3 = q11EdgeS001G005082P06LogH3 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH3 = N3.frac (141193505642332548399737298566650904467599893760335) (988325565290631085981333577789570259491450411013333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH4 = N3.frac (13136796590602928321130068) (118227523362958615935563091) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118227523362958615935563091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141189366470090155140190511112795751355921487287619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (13136796590602928321130068 : Int) * (141189366470090155140190511112795751355921487287619 : Int) = (591310320341894220969636265021873096915210388 : Int) * 1194217407706652686217809 * 118227523362958615935563091 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH4) = N3.frac (591310320341894220969636265021873096915210388) (141189366470090155140190511112795751355921487287619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141189366470090155140190511112795751355921487287619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (988325565290631085981333577789570259491450411013333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141189366470090155140190511112795751355921487287619 + (591310320341894220969636265021873096915210388 : Int) * 7) * (988325565290631085981333577789570259491450411013333 : Int) = (141193505642332548399737298566650904467599893760335 : Int) * 7 * 141189366470090155140190511112795751355921487287619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH4)) = N3.frac (141193505642332548399737298566650904467599893760335) (988325565290631085981333577789570259491450411013333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (988325565290631085981333577789570259491450411013333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (988325565290631085981333577789570259491450411013333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141193505642332548399737298566650904467599893760335 : Int) * 988325565290631085981333577789570259491450411013333 = (141193505642332548399737298566650904467599893760335 : Int) * 988325565290631085981333577789570259491450411013333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH4)) = q11EdgeS001G005082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 3 2 q11EdgeS001G005082P06LogH4 q11EdgeS001G005082P06LogH3 q11EdgeS001G005082P06LogH4_exact hBridge32
theorem q11EdgeS001G005082P06LogH2_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 2 4 = q11EdgeS001G005082P06LogH2 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH2 = N3.frac (168615338770247587745081440710153195682132397514143168094847690385989307296) (843053996108278266046129475902919122676925071721104080939628620596315033855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH3 = N3.frac (141193505642332548399737298566650904467599893760335) (988325565290631085981333577789570259491450411013333) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (988325565290631085981333577789570259491450411013333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168610799221655653209225895180583824535385014344220816187925724119263006771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (141193505642332548399737298566650904467599893760335 : Int) * (168610799221655653209225895180583824535385014344220816187925724119263006771 : Int) = (907909718386907171109105913874229349476633984470381384393253345260105 : Int) * 1194217407706652686217809 * 988325565290631085981333577789570259491450411013333 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH3) = N3.frac (907909718386907171109105913874229349476633984470381384393253345260105) (168610799221655653209225895180583824535385014344220816187925724119263006771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168610799221655653209225895180583824535385014344220816187925724119263006771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (843053996108278266046129475902919122676925071721104080939628620596315033855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168610799221655653209225895180583824535385014344220816187925724119263006771 + (907909718386907171109105913874229349476633984470381384393253345260105 : Int) * 5) * (843053996108278266046129475902919122676925071721104080939628620596315033855 : Int) = (168615338770247587745081440710153195682132397514143168094847690385989307296 : Int) * 5 * 168610799221655653209225895180583824535385014344220816187925724119263006771 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH3)) = N3.frac (168615338770247587745081440710153195682132397514143168094847690385989307296) (843053996108278266046129475902919122676925071721104080939628620596315033855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (843053996108278266046129475902919122676925071721104080939628620596315033855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (843053996108278266046129475902919122676925071721104080939628620596315033855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168615338770247587745081440710153195682132397514143168094847690385989307296 : Int) * 843053996108278266046129475902919122676925071721104080939628620596315033855 = (168615338770247587745081440710153195682132397514143168094847690385989307296 : Int) * 843053996108278266046129475902919122676925071721104080939628620596315033855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH3)) = q11EdgeS001G005082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 2 3 q11EdgeS001G005082P06LogH3 q11EdgeS001G005082P06LogH2 q11EdgeS001G005082P06LogH3_exact hBridge32
theorem q11EdgeS001G005082P06LogH1_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 1 5 = q11EdgeS001G005082P06LogH1 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH1 = N3.frac (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901) (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH2 = N3.frac (168615338770247587745081440710153195682132397514143168094847690385989307296) (843053996108278266046129475902919122676925071721104080939628620596315033855) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (843053996108278266046129475902919122676925071721104080939628620596315033855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (168615338770247587745081440710153195682132397514143168094847690385989307296 : Int) * (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) = (7589672968987950866950214899595814088436504305831963071407753673804711129912646330891584466336 : Int) * 1194217407706652686217809 * 843053996108278266046129475902919122676925071721104080939628620596315033855 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH2) = N3.frac (7589672968987950866950214899595814088436504305831963071407753673804711129912646330891584466336) (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 + (7589672968987950866950214899595814088436504305831963071407753673804711129912646330891584466336 : Int) * 3) * (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) = (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901 : Int) * 3 * 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH2)) = N3.frac (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901) (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901 : Int) * 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 = (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901 : Int) * 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH2)) = q11EdgeS001G005082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 1 4 q11EdgeS001G005082P06LogH2 q11EdgeS001G005082P06LogH1 q11EdgeS001G005082P06LogH2_exact hBridge32
theorem q11EdgeS001G005082P06LogH0_exact : hsum (q11EdgeS001G005082P06LogY ^ 2) 0 6 = q11EdgeS001G005082P06LogH0 := by
  have hBridge1 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt2 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge6 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge8 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G005082P06LogH0 = N3.frac (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396) (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G005082P06LogH1 = N3.frac (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901) (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695) := rfl
  have hInt19 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (45011758860974748241 : Int) * (335604175602689832313746289039673273585343051898111653983218284240197158323688520841090713497440901 : Int) * (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) = (15106134224964499479321160854390043519171968185056291961667635942904435475405279727418473469653902076416198336251205141 : Int) * 1194217407706652686217809 * 1006789757789162533088638016474321033313763846181417466060440629459570060837675824584279465738923695 := rfl
  have hBridge23 : ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH1) = N3.frac (15106134224964499479321160854390043519171968185056291961667635942904435475405279727418473469653902076416198336251205141) (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 + (15106134224964499479321160854390043519171968185056291961667635942904435475405279727418473469653902076416198336251205141 : Int) * 1) * (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) = (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396 : Int) * 1 * 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH1)) = N3.frac (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396) (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396 : Int) * 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 = (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396 : Int) * 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G005082P06LogY ^ 2) * q11EdgeS001G005082P06LogH1)) = q11EdgeS001G005082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 0 5 q11EdgeS001G005082P06LogH1 q11EdgeS001G005082P06LogH0 q11EdgeS001G005082P06LogH1_exact hBridge32
theorem q11EdgeS001G005082P06LogP0_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P06LogP0 := by
  have hBridge1 : q11EdgeS001G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G005082P06LogP1_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P06LogP1 := by
  have hBridge1 : q11EdgeS001G005082P06LogP1 = N3.frac (45011758860974748241) (1194217407706652686217809) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (45011758860974748241 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP0 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45011758860974748241 : Int) * 1194217407706652686217809 = (45011758860974748241 : Int) * 1194217407706652686217809 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP0 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 0 q11EdgeS001G005082P06LogP0 q11EdgeS001G005082P06LogP1 q11EdgeS001G005082P06LogP0_exact hBridge19
theorem q11EdgeS001G005082P06LogP2_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P06LogP2 := by
  have hBridge1 : q11EdgeS001G005082P06LogP2 = N3.frac (2026058435758538765147152464653332594081) (1426155216869597526668591021341371225817388760481) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP1 = N3.frac (45011758860974748241) (1194217407706652686217809) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1426155216869597526668591021341371225817388760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45011758860974748241 : Int) * (45011758860974748241 : Int) * (1426155216869597526668591021341371225817388760481 : Int) = (2026058435758538765147152464653332594081 : Int) * 1194217407706652686217809 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP1 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (2026058435758538765147152464653332594081) (1426155216869597526668591021341371225817388760481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1426155216869597526668591021341371225817388760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1426155216869597526668591021341371225817388760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2026058435758538765147152464653332594081 : Int) * 1426155216869597526668591021341371225817388760481 = (2026058435758538765147152464653332594081 : Int) * 1426155216869597526668591021341371225817388760481 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP1 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 1 q11EdgeS001G005082P06LogP1 q11EdgeS001G005082P06LogP2 q11EdgeS001G005082P06LogP1_exact hBridge19
theorem q11EdgeS001G005082P06LogP3_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P06LogP3 := by
  have hBridge1 : q11EdgeS001G005082P06LogP3 = N3.frac (91196453748607044979184646316687979191231885928528421761521) (1703139386077329830396221163440240651872575902466876931191168930497606129) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP2 = N3.frac (2026058435758538765147152464653332594081) (1426155216869597526668591021341371225817388760481) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (1426155216869597526668591021341371225817388760481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1703139386077329830396221163440240651872575902466876931191168930497606129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2026058435758538765147152464653332594081 : Int) * (45011758860974748241 : Int) * (1703139386077329830396221163440240651872575902466876931191168930497606129 : Int) = (91196453748607044979184646316687979191231885928528421761521 : Int) * 1426155216869597526668591021341371225817388760481 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP2 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (91196453748607044979184646316687979191231885928528421761521) (1703139386077329830396221163440240651872575902466876931191168930497606129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1703139386077329830396221163440240651872575902466876931191168930497606129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1703139386077329830396221163440240651872575902466876931191168930497606129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91196453748607044979184646316687979191231885928528421761521 : Int) * 1703139386077329830396221163440240651872575902466876931191168930497606129 = (91196453748607044979184646316687979191231885928528421761521 : Int) * 1703139386077329830396221163440240651872575902466876931191168930497606129 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP2 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 2 q11EdgeS001G005082P06LogP2 q11EdgeS001G005082P06LogP3 q11EdgeS001G005082P06LogP2_exact hBridge19
theorem q11EdgeS001G005082P06LogP4_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P06LogP4 := by
  have hBridge1 : q11EdgeS001G005082P06LogP4 = N3.frac (4104912785108336952377125592714814628827826212420446398417905409656608716234561) (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP3 = N3.frac (91196453748607044979184646316687979191231885928528421761521) (1703139386077329830396221163440240651872575902466876931191168930497606129) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (1703139386077329830396221163440240651872575902466876931191168930497606129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91196453748607044979184646316687979191231885928528421761521 : Int) * (45011758860974748241 : Int) * (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 : Int) = (4104912785108336952377125592714814628827826212420446398417905409656608716234561 : Int) * 1703139386077329830396221163440240651872575902466876931191168930497606129 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP3 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (4104912785108336952377125592714814628827826212420446398417905409656608716234561) (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4104912785108336952377125592714814628827826212420446398417905409656608716234561 : Int) * 2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 = (4104912785108336952377125592714814628827826212420446398417905409656608716234561 : Int) * 2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP3 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 3 q11EdgeS001G005082P06LogP3 q11EdgeS001G005082P06LogP4 q11EdgeS001G005082P06LogP3_exact hBridge19
theorem q11EdgeS001G005082P06LogP5_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P06LogP5 := by
  have hBridge1 : q11EdgeS001G005082P06LogP5 = N3.frac (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201) (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP4 = N3.frac (4104912785108336952377125592714814628827826212420446398417905409656608716234561) (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4104912785108336952377125592714814628827826212420446398417905409656608716234561 : Int) * (45011758860974748241 : Int) * (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 : Int) = (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201 : Int) * 2033918702604368753714420235301658653159118881174580739516041675675899112803385504210665587351361 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP4 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201) (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201 : Int) * 2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 = (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201 : Int) * 2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP4 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 4 q11EdgeS001G005082P06LogP4 q11EdgeS001G005082P06LogP5 q11EdgeS001G005082P06LogP4_exact hBridge19
theorem q11EdgeS001G005082P06LogP6_exact : (q11EdgeS001G005082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P06LogP6 := by
  have hBridge1 : q11EdgeS001G005082P06LogP6 = N3.frac (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441) (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641) := rfl
  have hBridge2 : q11EdgeS001G005082P06LogP5 = N3.frac (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201) (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049) := rfl
  have hBridge3 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hInt4 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge8 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge10 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge9.trans hBridge8
  have hInt11 : (2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184769344428628718392769243397978712762533365905547261711552766285045425421491390690135366478157201 : Int) * (45011758860974748241 : Int) * (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 : Int) = (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441 : Int) * 2428941120510267514676674725752599149661248573221901637418256563722238657383224032524669905775398071777154737321058588049 * 1194217407706652686217809 := rfl
  have hBridge15 : (q11EdgeS001G005082P06LogP5 * (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441) (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441 : Int) * 2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 = (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441 : Int) * 2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 := rfl
  have hBridge19 : (q11EdgeS001G005082P06LogP5 * (q11EdgeS001G005082P06LogY ^ 2)) = q11EdgeS001G005082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06LogY ^ 2) 5 q11EdgeS001G005082P06LogP5 q11EdgeS001G005082P06LogP6 q11EdgeS001G005082P06LogP5_exact hBridge19
def q11EdgeS001G005082P06LogPositive : QI := ⟨((748622675929 : Rat) / 1099511627776), ((748622675931 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P06LogPositive_exact : logPos q11EdgeS001G005082P06LogArgument q11EdgeS001G005082P06LogK = q11EdgeS001G005082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G005082P06LogArgument q11EdgeS001G005082P06LogK q11EdgeS001G005082P06LogDown q11EdgeS001G005082P06LogUp q11EdgeS001G005082P06LogY q11EdgeS001G005082P06LogH0 q11EdgeS001G005082P06LogP6 q11EdgeS001G005082P06LogPositive
    q11EdgeS001G005082P06LogDown_exact q11EdgeS001G005082P06LogUp_exact q11EdgeS001G005082P06LogY_exact q11EdgeS001G005082P06LogH0_exact q11EdgeS001G005082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06LogDown = N3.frac (543046733559) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G005082P06LogUp = N3.frac (1086093467119) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G005082P06LogY = N3.frac (-6709080329) (1092802547447) := rfl
  have hBridge7 : q11EdgeS001G005082P06LogH0 = N3.frac (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396) (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255) := rfl
  have hBridge8 : q11EdgeS001G005082P06LogP6 = N3.frac (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441) (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (543046733559 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543046733558 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G005082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1092802547447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1092802547446 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-6709080329 : Int) * 1 < (0 : Int) * 1092802547447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6709080328 rfl
  have hBridge16 : q11EdgeS001G005082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G005082P06LogY) = N3.frac (6709080329) (1092802547447) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-6709080329) (1092802547447))
  have hInt18 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-6709080329 : Int) * (1202340960786807384264433310408390969125837215713026366813998666678451039840171301379439021832291699431768011172260252289396 : Int) * (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) = (-8066602088765729784480453657193286807503400789596394906650136856444623639581288582075124906430029777647655241447263489103363918891284 : Int) * 1092802547447 * 1202325854652582419764953989247536579082318043744841310522036999042508135404695896099711603358822045529691594973924001084255 := rfl
  have hBridge22 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0) = N3.frac (-8066602088765729784480453657193286807503400789596394906650136856444623639581288582075124906430029777647655241447263489103363918891284) (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8066602088765729784480453657193286807503400789596394906650136856444623639581288582075124906430029777647655241447263489103363918891284 : Int) * (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) = (-16133204177531459568960907314386573615006801579192789813300273712889247279162577164150249812860059555295310482894526978206727837782568 : Int) * 1 * 1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) = N3.frac (-16133204177531459568960907314386573615006801579192789813300273712889247279162577164150249812860059555295310482894526978206727837782568) (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3169874611454277510126263349148305493074690552581259462393710307785148608817297920756906736645220129836953322246120600167492901568711789180533550088949621527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6709080329 : Int) * (8316793176321823946238704944749900997401436922065362529613965557684105421533316472345117513344392613111024956596233441 : Int) * (3169874611454277510126263349148305493074690552581259462393710307785148608817297920756906736645220129836953322246120600167492901568711789180533550088949621527 : Int) = (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 1092802547447 * 2900683768407863955726988400712742553624460605426394171616175884583400397591238358482361032055322203150231399888901580696218760732355799618364641 := rfl
  have hBridge32 : ((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) = N3.frac (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089) (3169874611454277510126263349148305493074690552581259462393710307785148608817297920756906736645220129836953322246120600167492901568711789180533550088949621527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1092802547447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-6709080329 : Int) * (-6709080329 : Int) * (1194217407706652686217809 : Int) = (45011758860974748241 : Int) * 1092802547447 * 1092802547447 := rfl
  have hBridge37 : (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) = N3.frac (45011758860974748241) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G005082P06LogY ^ 2) = (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogY) := pow_two q11EdgeS001G005082P06LogY
  have hBridge39 : (q11EdgeS001G005082P06LogY ^ 2) = N3.frac (45011758860974748241) (1194217407706652686217809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1194217407706652686217809 - (45011758860974748241 : Int) * 1) * (1194217407706652686217809 : Int) = (1194172395947791711469568 : Int) * 1 * 1194217407706652686217809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2)) = N3.frac (1194172395947791711469568) (1194217407706652686217809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3169874611454277510126263349148305493074690552581259462393710307785148608817297920756906736645220129836953322246120600167492901568711789180533550088949621527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1194217407706652686217809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3169755134355124929150825141244286550235718234977666955590854220191047037259318703539746067880330750086882358813624603480242642821847582855439562963003899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1194172395947791711469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 1194217407706652686217809 * (3169755134355124929150825141244286550235718234977666955590854220191047037259318703539746067880330750086882358813624603480242642821847582855439562963003899904 : Int) = (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 3169874611454277510126263349148305493074690552581259462393710307785148608817297920756906736645220129836953322246120600167492901568711789180533550088949621527 * (1194172395947791711469568 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))) = N3.frac (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089) (3169755134355124929150825141244286550235718234977666955590854220191047037259318703539746067880330750086882358813624603480242642821847582855439562963003899904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3169755134355124929150825141244286550235718234977666955590854220191047037259318703539746067880330750086882358813624603480242642821847582855439562963003899904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * (1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 : Int) = (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 1 * 3169755134355124929150825141244286550235718234977666955590854220191047037259318703539746067880330750086882358813624603480242642821847582855439562963003899904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2)))) = N3.frac (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089) (1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G005082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G005082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G005082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G005082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086093467119 : Int) * 549755813888 - (543046733559 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086093467118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (543046733559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1086093467118 : Int) = (1 : Int) * 1099511627776 * (543046733559 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) / q11EdgeS001G005082P06LogDown) = N3.frac (1) (1086093467118) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16133204177531459568960907314386573615006801579192789813300273712889247279162577164150249812860059555295310482894526978206727837782568 : Int) * 1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 - (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985) * (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) = (-97302157005038714445566871942737166549470388211672720793619027546090695271341480945500265690440567165601607587585631797825889825481497121367662812049313933 : Int) * 1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 * 1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) = N3.frac (-97302157005038714445566871942737166549470388211672720793619027546090695271341480945500265690440567165601607587585631797825889825481497121367662812049313933) (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G005082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-97302157005038714445566871942737166549470388211672720793619027546090695271341480945500265690440567165601607587585631797825889825481497121367662812049313933 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760) * (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Int) = (514551632795727252219431955280907877341013678388554784369310631997867656086762232263803777149043563642651440180319983673236814329277681655558222387557392701893411344414467 : Int) * 7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogK : Rat) * L2.lo)) = N3.frac (514551632795727252219431955280907877341013678388554784369310631997867656086762232263803777149043563642651440180319983673236814329277681655558222387557392701893411344414467) (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16133204177531459568960907314386573615006801579192789813300273712889247279162577164150249812860059555295310482894526978206727837782568 : Int) * 1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 + (55798033499622177611111248883256592606363460570163029799686736286741946479571426562742300407972259483076085029327868574505082089 : Int) * 1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985) * (2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920 : Int) = (-32434052335012904815188957128252277184416204033520077320351033827485363189903727649544300941007034123295780653387542572701098331573548942696325688999497681 : Int) * 1313904756825733525476269202422453020290472931718216167803243997985239990210473687544111271672545572975990393463768689922648654082146985 * 1584877567177562464575412570622143275117859117488833477795427110095523518629659351769873033940165375043441179406812301740121321410923791427719781481501949952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) = N3.frac (-32434052335012904815188957128252277184416204033520077320351033827485363189903727649544300941007034123295780653387542572701098331573548942696325688999497681) (2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086093467118 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32434052335012904815188957128252277184416204033520077320351033827485363189903727649544300941007034123295780653387542572701098331573548942696325688999497681 : Int) * 1086093467118 + (1 : Int) * 2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920) * (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) = (-97302156997742484355061357670809215813778467844244749892879552193504647295377580493792861262235026611705776601615285323744269625344917387790002427108388723 : Int) * 2641462611962604107625687617703572125196431862481389129659045183492539197716098919616455056566942291739068632344687169566868869018206319046199635802503249920 * 1086093467118 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) / q11EdgeS001G005082P06LogDown)) = N3.frac (-97302156997742484355061357670809215813778467844244749892879552193504647295377580493792861262235026611705776601615285323744269625344917387790002427108388723) (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G005082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-97302156997742484355061357670809215813778467844244749892879552193504647295377580493792861262235026611705776601615285323744269625344917387790002427108388723 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760) * (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Int) = (514551632796423074944578239585318407723033578063975420286624090530203911671950243051976024274798285981589695123754810843541954452375162547956891343550620104307599625226493 : Int) * 7924387835887812322877062853110716375589295587444167388977135550477617593148296758849365169700826875217205897034061508700606607054618957138598907407509749760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) / q11EdgeS001G005082P06LogDown)) + ((q11EdgeS001G005082P06LogK : Rat) * L2.hi)) = N3.frac (514551632796423074944578239585318407723033578063975420286624090530203911671950243051976024274798285981589695123754810843541954452375162547956891343550620104307599625226493) (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748622675929 : Int) * 755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 ≤ (514551632795727252219431955280907877341013678388554784369310631997867656086762232263803777149043563642651440180319983673236814329277681655558222387557392701893411344414467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576548291747591895208194207623786139695634292837434569768212719645366022682851176665185172819137263533898127568250600124438858318422309752231630765383424546695176773435392 rfl
  have hInt115 : (514551632795727252219431955280907877341013678388554784369310631997867656086762232263803777149043563642651440180319983673236814329277681655558222387557392701893411344414467 : Int) * 1099511627776 < ((748622675929 : Int)+1) * 755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179180223485239327600363574846031629888000616548644015758934149105932652200828857862532910533984195970916582765960893243767795949329284518340927390392575453304823226564607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogK : Rat) * L2.lo))) = N3.frac (748622675929) 1099511627776 := root129_rdn_cert (748622675929 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748622675931 : Int)-1) * 755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 < (514551632796423074944578239585318407723033578063975420286624090530203911671950243051976024274798285981589695123754810843541954452375162547956891343550620104307599625226493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585884953683883975660138581644171385057956838397727715962378161544908524501887307243779220870926484441989043825475694122912435176988324421531044669759773340068871109869567 rfl
  have hInt119 : (514551632796423074944578239585318407723033578063975420286624090530203911671950243051976024274798285981589695123754810843541954452375162547956891343550620104307599625226493 : Int) * 1099511627776 ≤ (748622675931 : Int) * 755728515232831222808557782469817769583634909386078585527146868751298674883680034527718083353121459504814710334211493368206654267751594270572558155776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169843561548947247148419200825646384525678070988350869564768707206390150381792727283938862482194975062825666508735799245294219090763269849041513486016226659931128890130432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) / q11EdgeS001G005082P06LogDown)) + ((q11EdgeS001G005082P06LogK : Rat) * L2.hi))) = N3.frac (748622675931) 1099511627776 := root129_rup_cert (748622675931 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G005082P06LogPositive.lo = N3.frac (748622675929) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G005082P06LogPositive.hi = N3.frac (748622675931) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748622675929 : Int) * 1099511627776 = (748622675929 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogK : Rat) * L2.lo))) = q11EdgeS001G005082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748622675931 : Int) * 1099511627776 = (748622675931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G005082P06LogY * q11EdgeS001G005082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G005082P06LogY) * q11EdgeS001G005082P06LogP6) / ((1 : Rat) - (q11EdgeS001G005082P06LogY ^ 2))))) + ((q11EdgeS001G005082P06LogUp - q11EdgeS001G005082P06LogDown) / q11EdgeS001G005082P06LogDown)) + ((q11EdgeS001G005082P06LogK : Rat) * L2.hi))) = q11EdgeS001G005082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G005082P06LogValue : QI := ⟨((748622675929 : Rat) / 1099511627776), ((748622675931 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G005082P06LogValue_exact : logI q11EdgeS001G005082P06LogArgument = q11EdgeS001G005082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G005082P06LogArgument q11EdgeS001G005082P06LogK q11EdgeS001G005082P06LogPositive q11EdgeS001G005082P06LogValue q11EdgeS001G005082P06LogK_exact q11EdgeS001G005082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06LogArgument = N3.frac (49510285031919857337134888054508037902814561) (25060980355371287241296828628707514025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25060980355371287241296828628707514025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25060980355371287241296828628707514024999999 rfl
  have hInt7 : (0 : Int) * 25060980355371287241296828628707514025000000 < (49510285031919857337134888054508037902814561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49510285031919857337134888054508037902814560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G005082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P06LogPositive.lo = N3.frac (748622675929) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G005082P06LogPositive.hi = N3.frac (748622675931) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G005082P06LogValue.lo = N3.frac (748622675929) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G005082P06LogValue.hi = N3.frac (748622675931) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748622675929 : Int) * 1099511627776 = (748622675929 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G005082P06LogPositive.lo = q11EdgeS001G005082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748622675931 : Int) * 1099511627776 = (748622675931 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G005082P06LogPositive.hi = q11EdgeS001G005082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G005082P06AtanMagnitude : Rat := ((7024990311454728684081 : Rat) / 399745113650000000000)
def q11EdgeS001G005082P06AtanReduced : Rat := ((399745113650000000000 : Rat) / 7024990311454728684081)
def q11EdgeS001G005082P06AtanRatio : Rat := ((399745113650000000000 : Rat) / 7024990311454728684081)
def q11EdgeS001G005082P06AtanDown : Rat := ((62565837263 : Rat) / 1099511627776)
def q11EdgeS001G005082P06AtanUp : Rat := ((3910364829 : Rat) / 68719476736)
def q11EdgeS001G005082P06AtanIndex : Nat := 0
theorem q11EdgeS001G005082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G005082P06AtanArgument = q11EdgeS001G005082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G005082P06AtanArgument = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (0 : Int) * 399745113650000000000 ≤ (7024990311454728684081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024990311454728684081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G005082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G005082P06AtanMagnitude = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024990311454728684081 : Int) * 399745113650000000000 = (7024990311454728684081 : Int) * 399745113650000000000 := rfl
  have hBridge11 : q11EdgeS001G005082P06AtanArgument = q11EdgeS001G005082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G005082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G005082P06AtanMagnitude = q11EdgeS001G005082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G005082P06AtanMagnitude = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt5 : (1 : Int) * 399745113650000000000 < (7024990311454728684081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6625245197804728684080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399745113650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399745113650000000000 * (7024990311454728684081 : Int) = (399745113650000000000 : Int) * 1 * (7024990311454728684081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G005082P06AtanMagnitude) = N3.frac (399745113650000000000) (7024990311454728684081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G005082P06AtanReduced = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hInt14 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399745113650000000000 : Int) * 7024990311454728684081 = (399745113650000000000 : Int) * 7024990311454728684081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G005082P06AtanMagnitude) = q11EdgeS001G005082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G005082P06AtanIndex_exact : atIdx q11EdgeS001G005082P06AtanReduced = q11EdgeS001G005082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G005082P06AtanReduced = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7024990311454728684081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7024990311454728684080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399745113650000000000 : Int) * 8 < (1 : Int) * 7024990311454728684081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3827029402254728684080 rfl
  have hBridge13 : q11EdgeS001G005082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G005082P06AtanIndex]
theorem q11EdgeS001G005082P06AtanRatio_exact : (q11EdgeS001G005082P06AtanReduced - (q11EdgeS001G005082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G005082P06AtanReduced * ((q11EdgeS001G005082P06AtanIndex : Rat) / 4)) = q11EdgeS001G005082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G005082P06AtanReduced = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G005082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G005082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G005082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399745113650000000000 : Int) * 1 - (0 : Int) * 7024990311454728684081) * (7024990311454728684081 : Int) = (399745113650000000000 : Int) * 7024990311454728684081 * 1 := rfl
  have hBridge16 : (q11EdgeS001G005082P06AtanReduced - ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (399745113650000000000) (7024990311454728684081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399745113650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7024990311454728684081 * 1 := rfl
  have hBridge22 : (q11EdgeS001G005082P06AtanReduced * ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G005082P06AtanReduced * ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399745113650000000000 : Int) * 1 * (7024990311454728684081 : Int) = (399745113650000000000 : Int) * 7024990311454728684081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P06AtanReduced - ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P06AtanReduced * ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399745113650000000000) (7024990311454728684081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G005082P06AtanRatio = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hInt35 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7024990311454728684081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399745113650000000000 : Int) * 7024990311454728684081 = (399745113650000000000 : Int) * 7024990311454728684081 := rfl
  have hBridge38 : ((q11EdgeS001G005082P06AtanReduced - ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G005082P06AtanReduced * ((q11EdgeS001G005082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G005082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G005082P06AtanDown_exact : rdn q11EdgeS001G005082P06AtanRatio = q11EdgeS001G005082P06AtanDown := by
  have hBridge1 : q11EdgeS001G005082P06AtanRatio = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hInt2 : 0 < (7024990311454728684081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62565837263 : Int) * 7024990311454728684081 ≤ (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4185377102370015289697 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 < ((62565837263 : Int)+1) * 7024990311454728684081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839613209084713394383 rfl
  have hBridge5 : (rdn q11EdgeS001G005082P06AtanRatio) = N3.frac (62565837263) 1099511627776 := root129_rdn_cert (62565837263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62565837263 : Int) * 1099511627776 = (62565837263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G005082P06AtanRatio) = q11EdgeS001G005082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G005082P06AtanUp_exact : rup q11EdgeS001G005082P06AtanRatio = q11EdgeS001G005082P06AtanUp := by
  have hBridge1 : q11EdgeS001G005082P06AtanRatio = N3.frac (399745113650000000000) (7024990311454728684081) := rfl
  have hInt2 : 0 < (7024990311454728684081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62565837264 : Int)-1) * 7024990311454728684081 < (399745113650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4185377102370015289696 rfl
  have hInt4 : (399745113650000000000 : Int) * 1099511627776 ≤ (62565837264 : Int) * 7024990311454728684081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2839613209084713394384 rfl
  have hBridge5 : (rup q11EdgeS001G005082P06AtanRatio) = N3.frac (62565837264) 1099511627776 := root129_rup_cert (62565837264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G005082P06AtanUp = N3.frac (3910364829) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62565837264 : Int) * 68719476736 = (3910364829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G005082P06AtanRatio) = q11EdgeS001G005082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G005082P06AtanH0 : Rat := ((8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G005082P06AtanH1 : Rat := ((2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G005082P06AtanH2 : Rat := ((1221600221707333846349269065762673158930569543005843804309649151063505671013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G005082P06AtanH3 : Rat := ((144325238757204104462368446175105900947296613687679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G005082P06AtanH4 : Rat := ((13262953659829139127787415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G005082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G005082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G005082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G005082P06AtanP1 : Rat := ((3914483992420199331169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G005082P06AtanP2 : Rat := ((15323184926913983174796881771210874934906561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G005082P06AtanP3 : Rat := ((59982362109299269156367889422164945326695352777178555343709899809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G005082P06AtanP4 : Rat := ((234799996304403891890165768980657106477406028617333037256629396336570908338905800846721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G005082P06AtanP5 : Rat := ((919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G005082P06AtanP6 : Rat := ((3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G005082P06AtanH6_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 6 0 = q11EdgeS001G005082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G005082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G005082P06AtanH5_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 5 1 = q11EdgeS001G005082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3914483992420199331169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH6)) = q11EdgeS001G005082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 5 0 q11EdgeS001G005082P06AtanH6 q11EdgeS001G005082P06AtanH5 q11EdgeS001G005082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7e5940ef197fb080 : q11EdgeS001G005082P06AtanH4 = N3.frac (13262953659829139127787415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanH4_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 4 2 = q11EdgeS001G005082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH4 = N3.frac (13262953659829139127787415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5940ef197fb080
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3914483992420199331169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3914483992420199331169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH5) = N3.frac (-3914483992420199331169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3914483992420199331169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262953659829139127787415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH5)) = N3.frac (13262953659829139127787415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262953659829139127787415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262953659829139127787415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH5)) = q11EdgeS001G005082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 4 1 q11EdgeS001G005082P06AtanH5 q11EdgeS001G005082P06AtanH4 q11EdgeS001G005082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49ec06a3d256e8ee : q11EdgeS001G005082P06AtanH3 = N3.frac (144325238757204104462368446175105900947296613687679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanH3_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 3 3 = q11EdgeS001G005082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH3 = N3.frac (144325238757204104462368446175105900947296613687679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ec06a3d256e8ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH4 = N3.frac (13262953659829139127787415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e5940ef197fb080
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3914483992420199331169 : Int) * (13262953659829139127787415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51917619793612062828050323400873999805815438135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH4) = N3.frac (-51917619793612062828050323400873999805815438135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51917619793612062828050323400873999805815438135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144325238757204104462368446175105900947296613687679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH4)) = N3.frac (144325238757204104462368446175105900947296613687679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144325238757204104462368446175105900947296613687679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144325238757204104462368446175105900947296613687679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH4)) = q11EdgeS001G005082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 3 2 q11EdgeS001G005082P06AtanH4 q11EdgeS001G005082P06AtanH3 q11EdgeS001G005082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78f90bd1da939a53 : q11EdgeS001G005082P06AtanH2 = N3.frac (1221600221707333846349269065762673158930569543005843804309649151063505671013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanH2_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 2 4 = q11EdgeS001G005082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH2 = N3.frac (1221600221707333846349269065762673158930569543005843804309649151063505671013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78f90bd1da939a53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH3 = N3.frac (144325238757204104462368446175105900947296613687679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_49ec06a3d256e8ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3914483992420199331169 : Int) * (144325238757204104462368446175105900947296613687679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-564958836817298810391220450433874507575359505792026733724789286455966751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH3) = N3.frac (-564958836817298810391220450433874507575359505792026733724789286455966751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-564958836817298810391220450433874507575359505792026733724789286455966751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221600221707333846349269065762673158930569543005843804309649151063505671013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH3)) = N3.frac (1221600221707333846349269065762673158930569543005843804309649151063505671013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221600221707333846349269065762673158930569543005843804309649151063505671013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221600221707333846349269065762673158930569543005843804309649151063505671013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH3)) = q11EdgeS001G005082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 2 3 q11EdgeS001G005082P06AtanH3 q11EdgeS001G005082P06AtanH2 q11EdgeS001G005082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dd1b37b95f2dac3a : q11EdgeS001G005082P06AtanH1 = N3.frac (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanH1_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 1 5 = q11EdgeS001G005082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH1 = N3.frac (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd1b37b95f2dac3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH2 = N3.frac (1221600221707333846349269065762673158930569543005843804309649151063505671013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78f90bd1da939a53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3914483992420199331169 : Int) * (1221600221707333846349269065762673158930569543005843804309649151063505671013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4781934513010324846651325196326938425567283053807304895701799761403879817631540651900101150704197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH2) = N3.frac (-4781934513010324846651325196326938425567283053807304895701799761403879817631540651900101150704197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4781934513010324846651325196326938425567283053807304895701799761403879817631540651900101150704197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH2)) = N3.frac (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH2)) = q11EdgeS001G005082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 1 4 q11EdgeS001G005082P06AtanH2 q11EdgeS001G005082P06AtanH1 q11EdgeS001G005082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fbe12dd8d76de31f : q11EdgeS001G005082P06AtanH0 = N3.frac (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanH0_exact : hsum (-q11EdgeS001G005082P06AtanDown ^ 2) 0 6 = q11EdgeS001G005082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge8 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (-3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G005082P06AtanH0 = N3.frac (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fbe12dd8d76de31f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G005082P06AtanH1 = N3.frac (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dd1b37b95f2dac3a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3914483992420199331169 : Int) * (2462283091975640820319598745429505753940556440268126644393131257273259903459008294624621109261041083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9638567748345559353479719196385553335924128918446144839689951176353591519949605275605079776276917356689371670905231416027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH1) = N3.frac (-9638567748345559353479719196385553335924128918446144839689951176353591519949605275605079776276917356689371670905231416027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9638567748345559353479719196385553335924128918446144839689951176353591519949605275605079776276917356689371670905231416027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH1)) = N3.frac (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G005082P06AtanDown ^ 2)) * q11EdgeS001G005082P06AtanH1)) = q11EdgeS001G005082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G005082P06AtanDown ^ 2) 0 5 q11EdgeS001G005082P06AtanH1 q11EdgeS001G005082P06AtanH0 q11EdgeS001G005082P06AtanH1_exact hBridge33
theorem q11EdgeS001G005082P06AtanP0_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G005082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G005082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ab23b6c7cd6d33db : q11EdgeS001G005082P06AtanP1 = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP1_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G005082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP1 = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab23b6c7cd6d33db
  have hBridge2 : q11EdgeS001G005082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP0 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3914483992420199331169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3914483992420199331169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP0 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 0 q11EdgeS001G005082P06AtanP0 q11EdgeS001G005082P06AtanP1 q11EdgeS001G005082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e468e8359eb01018 : q11EdgeS001G005082P06AtanP2 = N3.frac (15323184926913983174796881771210874934906561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP2_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G005082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP2 = N3.frac (15323184926913983174796881771210874934906561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e468e8359eb01018
  have hBridge2 : q11EdgeS001G005082P06AtanP1 = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ab23b6c7cd6d33db
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3914483992420199331169 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15323184926913983174796881771210874934906561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP1 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (15323184926913983174796881771210874934906561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15323184926913983174796881771210874934906561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15323184926913983174796881771210874934906561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP1 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 1 q11EdgeS001G005082P06AtanP1 q11EdgeS001G005082P06AtanP2 q11EdgeS001G005082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_27afb19eb4b645af : q11EdgeS001G005082P06AtanP3 = N3.frac (59982362109299269156367889422164945326695352777178555343709899809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP3_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G005082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP3 = N3.frac (59982362109299269156367889422164945326695352777178555343709899809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27afb19eb4b645af
  have hBridge2 : q11EdgeS001G005082P06AtanP2 = N3.frac (15323184926913983174796881771210874934906561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e468e8359eb01018
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15323184926913983174796881771210874934906561 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (59982362109299269156367889422164945326695352777178555343709899809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP2 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (59982362109299269156367889422164945326695352777178555343709899809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59982362109299269156367889422164945326695352777178555343709899809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (59982362109299269156367889422164945326695352777178555343709899809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP2 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 2 q11EdgeS001G005082P06AtanP2 q11EdgeS001G005082P06AtanP3 q11EdgeS001G005082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a31c6ed3fa9434ec : q11EdgeS001G005082P06AtanP4 = N3.frac (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP4_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G005082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP4 = N3.frac (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a31c6ed3fa9434ec
  have hBridge2 : q11EdgeS001G005082P06AtanP3 = N3.frac (59982362109299269156367889422164945326695352777178555343709899809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_27afb19eb4b645af
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59982362109299269156367889422164945326695352777178555343709899809 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP3 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP3 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 3 q11EdgeS001G005082P06AtanP3 q11EdgeS001G005082P06AtanP4 q11EdgeS001G005082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_db7491bca29ec93a : q11EdgeS001G005082P06AtanP5 = N3.frac (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP5_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G005082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP5 = N3.frac (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db7491bca29ec93a
  have hBridge2 : q11EdgeS001G005082P06AtanP4 = N3.frac (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a31c6ed3fa9434ec
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (234799996304403891890165768980657106477406028617333037256629396336570908338905800846721 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP4 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP4 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 4 q11EdgeS001G005082P06AtanP4 q11EdgeS001G005082P06AtanP5 q11EdgeS001G005082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b67c73582f5e97c : q11EdgeS001G005082P06AtanP6 = N3.frac (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanP6_exact : (q11EdgeS001G005082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G005082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G005082P06AtanP6 = N3.frac (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b67c73582f5e97c
  have hBridge2 : q11EdgeS001G005082P06AtanP5 = N3.frac (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_db7491bca29ec93a
  have hBridge3 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62565837263 : Int) * (62565837263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3914483992420199331169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G005082P06AtanDown ^ 2) = (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanDown) := pow_two q11EdgeS001G005082P06AtanDown
  have hBridge10 : (q11EdgeS001G005082P06AtanDown ^ 2) = N3.frac (3914483992420199331169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919120826953910995312146712002640640281056091746776898908867183931893295817477382709380422487318478086746849 : Int) * (3914483992420199331169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G005082P06AtanP5 * (q11EdgeS001G005082P06AtanDown ^ 2)) = N3.frac (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G005082P06AtanP5 * (q11EdgeS001G005082P06AtanDown ^ 2)) = q11EdgeS001G005082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G005082P06AtanDown ^ 2) 5 q11EdgeS001G005082P06AtanP5 q11EdgeS001G005082P06AtanP6 q11EdgeS001G005082P06AtanP5_exact hBridge19
def q11EdgeS001G005082P06AtanSeries : QI := ⟨((8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Rat) / (45045 * 2 ^ 520)), ((8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P06AtanShifted : QI := ⟨((8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Rat) / (45045 * 2 ^ 520)), ((8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G005082P06AtanPositive : QI := ⟨((4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G005082P06AtanValue : QI := ⟨((416152596777 : Rat) / 274877906944), ((832305193555 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_74289ed2871a1509 : q11EdgeS001G005082P06AtanSeries.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aaf95f0f6112835b : q11EdgeS001G005082P06AtanSeries.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanSeries_exact : atser q11EdgeS001G005082P06AtanRatio = q11EdgeS001G005082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G005082P06AtanRatio q11EdgeS001G005082P06AtanDown q11EdgeS001G005082P06AtanUp q11EdgeS001G005082P06AtanH0 q11EdgeS001G005082P06AtanP6 q11EdgeS001G005082P06AtanSeries
    q11EdgeS001G005082P06AtanDown_exact q11EdgeS001G005082P06AtanUp_exact q11EdgeS001G005082P06AtanH0_exact q11EdgeS001G005082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06AtanDown = N3.frac (62565837263) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G005082P06AtanUp = N3.frac (3910364829) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G005082P06AtanH0 = N3.frac (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fbe12dd8d76de31f
  have hBridge7 : q11EdgeS001G005082P06AtanP6 = N3.frac (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2b67c73582f5e97c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62565837263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62565837263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G005082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (62565837263 : Int) * (8937857259822792703804280211794050591216506443234813327118544719236990418768405134116116069339400668568715119214664833131813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (559204522797995956524402356733957742561640879326820277920682453613169568070554256507162607339908166143623629281792364312814062786147819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) = N3.frac (559204522797995956524402356733957742561640879326820277920682453613169568070554256507162607339908166143623629281792364312814062786147819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62565837263 : Int) * (3597883764211100669691716935108690190873936513604799178307131612188481841301269834988306313380071304107927199643287216712818236481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) = N3.frac (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat)) = N3.frac (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((559204522797995956524402356733957742561640879326820277920682453613169568070554256507162607339908166143623629281792364312814062786147819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) - ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat))) = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((559204522797995956524402356733957742561640879326820277920682453613169568070554256507162607339908166143623629281792364312814062786147819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (225104610082821588078042278141071441699303119658391450885760116280507382165885840651129236310933020680152756561133219651222399589768895791503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8788478218725073799297655677947795079355978781622107506283527025714743896910357151874605653486550054973201309243581357292765537890884218629317902616472884549767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) + ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat))) = N3.frac (8788478218725073799297655677947795079355978781622107506283527025714743896910357151874605653486550054973201309243581357292765537890884218629317902616472884549767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3910364829 : Int) * 1099511627776 - (62565837263 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G005082P06AtanUp - q11EdgeS001G005082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8788478218725073799297655677947795079355978781622107506283527025714743896910357151874605653486550054973201309243581357292765537890884218629317902616472884549767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) + ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P06AtanUp - q11EdgeS001G005082P06AtanDown)) = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G005082P06AtanSeries.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74289ed2871a1509
  have hBridge52 : q11EdgeS001G005082P06AtanSeries.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf95f0f6112835b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) - ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat))) = q11EdgeS001G005082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanH0) + ((q11EdgeS001G005082P06AtanDown * q11EdgeS001G005082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G005082P06AtanUp - q11EdgeS001G005082P06AtanDown)) = q11EdgeS001G005082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e39cd0f24b5d23e3 : q11EdgeS001G005082P06AtanShifted.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11ba4012eab46c8a : q11EdgeS001G005082P06AtanShifted.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanShifted_exact : atanS q11EdgeS001G005082P06AtanReduced = q11EdgeS001G005082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G005082P06AtanReduced q11EdgeS001G005082P06AtanRatio q11EdgeS001G005082P06AtanIndex q11EdgeS001G005082P06AtanSeries q11EdgeS001G005082P06AtanShifted
    q11EdgeS001G005082P06AtanIndex_exact q11EdgeS001G005082P06AtanRatio_exact q11EdgeS001G005082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06AtanSeries.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74289ed2871a1509
  have hBridge5 : q11EdgeS001G005082P06AtanSeries.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaf95f0f6112835b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G005082P06AtanSeries.lo) = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G005082P06AtanSeries.hi) = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G005082P06AtanShifted.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e39cd0f24b5d23e3
  have hBridge17 : q11EdgeS001G005082P06AtanShifted.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11ba4012eab46c8a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G005082P06AtanSeries.lo) = q11EdgeS001G005082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G005082P06AtanSeries.hi) = q11EdgeS001G005082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G005082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5fc5450405f7deb1 : q11EdgeS001G005082P06AtanPositive.lo = N3.frac (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b09b6557d4f8b086 : q11EdgeS001G005082P06AtanPositive.hi = N3.frac (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G005082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G005082P06AtanPositive_exact : atanP q11EdgeS001G005082P06AtanMagnitude = q11EdgeS001G005082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G005082P06AtanMagnitude q11EdgeS001G005082P06AtanReduced q11EdgeS001G005082P06AtanShifted q11EdgeS001G005082P06AtanPositive
    q11EdgeS001G005082P06AtanReduced_exact q11EdgeS001G005082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06AtanMagnitude = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (1 : Int) * 399745113650000000000 < (7024990311454728684081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6625245197804728684080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G005082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G005082P06AtanShifted.lo = N3.frac (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e39cd0f24b5d23e3
  have hBridge24 : q11EdgeS001G005082P06AtanShifted.hi = N3.frac (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11ba4012eab46c8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8788478218865692962746639548010379126572011957864553109619870651205194622156682021849741995844869243385696305084475761405129299219209672693791443428094725527687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P06AtanShifted.hi) = N3.frac (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8788478218725072239322707803994189698522991263997016530112907793061989258592751327958447243897674342647593674477748043834162569237672035658088745518025049433977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P06AtanShifted.lo) = N3.frac (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G005082P06AtanPositive.lo = N3.frac (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc5450405f7deb1
  have hBridge46 : q11EdgeS001G005082P06AtanPositive.hi = N3.frac (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b09b6557d4f8b086
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G005082P06AtanShifted.hi) = q11EdgeS001G005082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G005082P06AtanShifted.lo) = q11EdgeS001G005082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G005082P06AtanValue_exact : atanI q11EdgeS001G005082P06AtanArgument = q11EdgeS001G005082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G005082P06AtanArgument q11EdgeS001G005082P06AtanMagnitude q11EdgeS001G005082P06AtanPositive q11EdgeS001G005082P06AtanValue
    q11EdgeS001G005082P06AtanMagnitude_exact q11EdgeS001G005082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06AtanArgument = N3.frac (7024990311454728684081) (399745113650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399745113650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399745113649999999999 rfl
  have hInt7 : (0 : Int) * 399745113650000000000 ≤ (7024990311454728684081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024990311454728684081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G005082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G005082P06AtanPositive.lo = N3.frac (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5fc5450405f7deb1
  have hBridge10 : q11EdgeS001G005082P06AtanPositive.hi = N3.frac (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b09b6557d4f8b086
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664610387108 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2937752839744922808466353696060323079005538584890727964947816694260631933478283011917475542784406107359950734530894593401196031716764713145770558492590618560112748749737951232 rfl
  have hInt13 : (4464647676539540239824041671205816295569617413809781744270658908052930210657255080776357153059171706225189973638358541523702159864040961151927967159927114699827221525774905557 : Int) * 1099511627776 < ((1664610387108 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11244758908711402228528901811660997226434234389469103897680499257175003702688294576862483392000947817283079199624274571007794705423437455973112012678219839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G005082P06AtanPositive.lo) = N3.frac (1664610387108) 1099511627776 := root129_rdn_cert (1664610387108 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664610387110 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2937785571003027396057730497402994030927690720095233150422500425872951603316495327486548010816828148448300477219710916130364288807549713376590559939394004665878453218101428223 rfl
  have hInt17 : (4464647676542222367284464068257010442957644986395919324630818155277367797326783368858266842651295947918834580765371095094322649191435652145454580353127946430575464719609843499 : Int) * 1099511627776 ≤ (1664610387110 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11212027650606814637152100468990045304282099184963918422996767644855333864475979007790015359578906728933336510807951841839537614638437225153110565874833734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G005082P06AtanPositive.hi) = N3.frac (1664610387110) 1099511627776 := root129_rup_cert (1664610387110 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G005082P06AtanValue.lo = N3.frac (416152596777) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G005082P06AtanValue.hi = N3.frac (832305193555) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664610387108 : Int) * 274877906944 = (416152596777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G005082P06AtanPositive.lo) = q11EdgeS001G005082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664610387110 : Int) * 549755813888 = (832305193555 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G005082P06AtanPositive.hi) = q11EdgeS001G005082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G005082P06 : EV := ⟨⟨((-884742647063 : Rat) / 1099511627776), ((-221185661765 : Rat) / 274877906944)⟩, ⟨((748622675929 : Rat) / 2199023255552), ((748622675931 : Rat) / 2199023255552)⟩, ⟨((416152596777 : Rat) / 274877906944), ((832305193555 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G005082P06AtU_exact : edge q11EdgeS001G005082P06U q11EdgeS001G005082Y = q11EdgeS001G005082P06 := by
  refine q11Edge082_exact q11EdgeS001G005082P06U q11EdgeS001G005082Y q11EdgeS001G005082P06LogArgument q11EdgeS001G005082P06AtanArgument q11EdgeS001G005082P06LogValue q11EdgeS001G005082P06AtanValue q11EdgeS001G005082P06
    q11EdgeS001G005082P06LogArgument_exact q11EdgeS001G005082P06AtanArgument_exact q11EdgeS001G005082P06LogValue_exact q11EdgeS001G005082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G005082P06U = N3.frac (7024990311454728684081) (5006094321461720845000) := rfl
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
  have hInt18 : (0 : Int) * 5006094321461720845000 ≤ (7024990311454728684081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7024990311454728684081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G005082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001218864292344169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001218864292344168 rfl
  have hInt22 : (0 : Int) * 1001218864292344169 ≤ (79949022730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79949022730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G005082P06LogValue.lo = N3.frac (748622675929) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G005082P06LogValue.hi = N3.frac (748622675931) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748622675929 : Int) * (2199023255552 : Int) = (748622675929 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) = N3.frac (748622675929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748622675931 : Int) * (2199023255552 : Int) = (748622675931 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) = N3.frac (748622675931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G005082P06AtanValue.lo = N3.frac (416152596777) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G005082P06AtanValue.hi = N3.frac (832305193555) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748622675929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450400579623 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450400579623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7024990311454728684081 : Int) * (-1450400579623 : Int) * (11008517832381133795920120381440000 : Int) = (-10189050019579897779715286453081463 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189050019579897779715286453081463) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79949022730000000 : Int) * (416152596777 : Int) * (2150101139136940194515648512 : Int) = (259929636084944513603203125 : Int) * 1001218864292344169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.lo) = N3.frac (259929636084944513603203125) (2150101139136940194515648512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150101139136940194515648512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189050019579897779715286453081463 : Int) * 2150101139136940194515648512 + (259929636084944513603203125 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-8858210282824981870066886453081463 : Int) * 11008517832381133795920120381440000 * 2150101139136940194515648512 := rfl
  have hBridge57 : ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.lo)) = N3.frac (-8858210282824981870066886453081463) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748622675931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450400579621 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450400579621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5006094321461720845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7024990311454728684081 : Int) * (-1450400579621 : Int) * (11008517832381133795920120381440000 : Int) = (-10189050019565847799092376995713301 : Int) * 5006094321461720845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189050019565847799092376995713301) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001218864292344169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (79949022730000000 : Int) * (832305193555 : Int) * (4300202278273880389031297024 : Int) = (519859272170513628946484375 : Int) * 1001218864292344169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.hi) = N3.frac (519859272170513628946484375) (4300202278273880389031297024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4300202278273880389031297024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11008517832381133795920120381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189050019565847799092376995713301 : Int) * 4300202278273880389031297024 + (519859272170513628946484375 : Int) * 11008517832381133795920120381440000) * (11008517832381133795920120381440000 : Int) = (-8858210282809332908989376995713301 : Int) * 11008517832381133795920120381440000 * 4300202278273880389031297024 := rfl
  have hBridge77 : ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.hi)) = N3.frac (-8858210282809332908989376995713301) (11008517832381133795920120381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-884742647063 : Int) * 11008517832381133795920120381440000 ≤ (-8858210282824981870066886453081463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10126099228605681953080421449203712 rfl
  have hInt80 : (-8858210282824981870066886453081463 : Int) * 1099511627776 < ((-884742647063 : Int)+1) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882418603775451842839698932236287 rfl
  have hBridge81 : (rdn ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.lo))) = N3.frac (-884742647063) 1099511627776 := root129_rdn_cert (-884742647063 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11008517832381133795920120381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-884742647060 : Int)-1) * 11008517832381133795920120381440000 < (-8858210282809332908989376995713301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5315278231179104736142458223591423 rfl
  have hInt84 : (-8858210282809332908989376995713301 : Int) * 1099511627776 ≤ (-884742647060 : Int) * 11008517832381133795920120381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693239601202029059777662157848576 rfl
  have hBridge85 : (rup ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.hi))) = N3.frac (-884742647060) 1099511627776 := root129_rup_cert (-884742647060 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G005082P06.g.lo = N3.frac (-884742647063) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-884742647063 : Int) * 1099511627776 = (-884742647063 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.lo))) = q11EdgeS001G005082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G005082P06.g.hi = N3.frac (-221185661765) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-884742647060 : Int) * 274877906944 = (-221185661765 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G005082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G005082Y * q11EdgeS001G005082P06AtanValue.hi))) = q11EdgeS001G005082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G005082P06.l.lo = N3.frac (748622675929) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748622675929 : Int) * 2199023255552 = (748622675929 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.lo) = q11EdgeS001G005082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G005082P06.l.hi = N3.frac (748622675931) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748622675931 : Int) * 2199023255552 = (748622675931 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G005082P06LogValue.hi) = q11EdgeS001G005082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G005082P06.a.lo = N3.frac (416152596777) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416152596777 : Int) * 274877906944 = (416152596777 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G005082P06AtanValue.lo = q11EdgeS001G005082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G005082P06.a.hi = N3.frac (832305193555) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832305193555 : Int) * 549755813888 = (832305193555 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G005082P06AtanValue.hi = q11EdgeS001G005082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G005082P06_exact : edge (q11EdgeS001G005082X - pinnedEdge 6) q11EdgeS001G005082Y = q11EdgeS001G005082P06 := by
  rw [q11EdgeS001G005082P06U_exact]
  exact q11EdgeS001G005082P06AtU_exact

end Li2Lean.P0.Q11Data
end
