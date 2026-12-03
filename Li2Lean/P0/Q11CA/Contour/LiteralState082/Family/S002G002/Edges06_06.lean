/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082P06U : Rat := ((280356469061914121169 : Rat) / 200802930740815405000)
def q11EdgeS002G002082P06LogArgument : Rat := ((79441879564446022860291342922129613926561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082P06AtanArgument : Rat := ((280356469061914121169 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082P06U_exact : q11EdgeS002G002082X - pinnedEdge 6 = q11EdgeS002G002082P06U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (32 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (280356469061914121169 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 6) = N3.frac (280356469061914121169) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P06U = N3.frac (280356469061914121169) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280356469061914121169 : Int) * 200802930740815405000 = (280356469061914121169 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 6) = q11EdgeS002G002082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P06LogArgument_exact : q11EdgeS002G002082P06U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P06LogArgument := by
  have hBridge1 : q11EdgeS002G002082P06U = N3.frac (280356469061914121169) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280356469061914121169 : Int) * (280356469061914121169 : Int) * (40321816994100708375080764285314025000000 : Int) = (78599749744864009788191342922129613926561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082P06U * q11EdgeS002G002082P06U) = N3.frac (78599749744864009788191342922129613926561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06U ^ 2) = (q11EdgeS002G002082P06U * q11EdgeS002G002082P06U) := pow_two q11EdgeS002G002082P06U
  have hBridge8 : (q11EdgeS002G002082P06U ^ 2) = N3.frac (78599749744864009788191342922129613926561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78599749744864009788191342922129613926561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P06U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P06LogArgument = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 = (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P06U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P06AtanArgument_exact : q11EdgeS002G002082P06U / q11EdgeS002G002082Y = q11EdgeS002G002082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P06U = N3.frac (280356469061914121169) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280356469061914121169 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (280356469061914121169 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P06U / q11EdgeS002G002082Y) = N3.frac (280356469061914121169) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P06AtanArgument = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (280356469061914121169 : Int) * 29019473110000000000 = (280356469061914121169 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P06U / q11EdgeS002G002082Y) = q11EdgeS002G002082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P06LogK : Int := 1
def q11EdgeS002G002082P06LogDown : Rat := ((1083126664731 : Rat) / 1099511627776)
def q11EdgeS002G002082P06LogUp : Rat := ((270781666183 : Rat) / 274877906944)
def q11EdgeS002G002082P06LogY : Rat := ((-16384963045 : Rat) / 2182638292507)
theorem q11EdgeS002G002082P06LogK_exact : logRed q11EdgeS002G002082P06LogArgument = q11EdgeS002G002082P06LogK := by
  have hBridge1 : q11EdgeS002G002082P06LogArgument = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19813062993149751935683398724658249548959 : Int) * 79441879564446022860291342922129613926561 + (39035615987614534131427447459936451796448 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P06LogArgument.num = (79441879564446022860291342922129613926561 : Int) ∧ q11EdgeS002G002082P06LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (-19813062993149751935683398724658249548959) (39035615987614534131427447459936451796448) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79441879564446022860291342922129613926561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79441879564446022860291342922129613926561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79441879564446022860291342922129613926561 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79441879564446022860291342922129613926561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P06LogArgument / pow2z (1 : Int)) = N3.frac (79441879564446022860291342922129613926561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80643633988201416750161528570628050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80643633988201416750161528570628049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (79441879564446022860291342922129613926561 : Int) * 3 ≤ (4 : Int) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84248897259467598419772085516123358220317 rfl
  have hBridge42 : (q11EdgeS002G002082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80643633988201416750161528570628050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80643633988201416750161528570628049999999 rfl
  have hInt45 : (2 : Int) * 80643633988201416750161528570628050000000 ≤ (79441879564446022860291342922129613926561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77038370716935235080550971625132741779683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79441879564446022860291342922129613926561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G002082P06LogDown_exact : rdn (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK) = q11EdgeS002G002082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogArgument = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79441879564446022860291342922129613926561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK) = N3.frac (79441879564446022860291342922129613926561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80643633988201416750161528570628050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083126664731 : Int) * 80643633988201416750161528570628050000000 ≤ (79441879564446022860291342922129613926561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60884160756828343698622654393219481758336 rfl
  have hInt18 : (79441879564446022860291342922129613926561 : Int) * 1099511627776 < ((1083126664731 : Int)+1) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19759473231373073051538874177408568241663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK)) = N3.frac (1083126664731) 1099511627776 := root129_rdn_cert (1083126664731 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P06LogDown = N3.frac (1083126664731) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083126664731 : Int) * 1099511627776 = (1083126664731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK)) = q11EdgeS002G002082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P06LogUp_exact : rup (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK) = q11EdgeS002G002082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogArgument = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79441879564446022860291342922129613926561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (79441879564446022860291342922129613926561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK) = N3.frac (79441879564446022860291342922129613926561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80643633988201416750161528570628050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083126664732 : Int)-1) * 80643633988201416750161528570628050000000 < (79441879564446022860291342922129613926561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60884160756828343698622654393219481758335 rfl
  have hInt18 : (79441879564446022860291342922129613926561 : Int) * 1099511627776 ≤ (1083126664732 : Int) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19759473231373073051538874177408568241664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK)) = N3.frac (1083126664732) 1099511627776 := root129_rup_cert (1083126664732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P06LogUp = N3.frac (270781666183) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083126664732 : Int) * 274877906944 = (270781666183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P06LogArgument / pow2z q11EdgeS002G002082P06LogK)) = q11EdgeS002G002082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P06LogY_exact : logCoordinate q11EdgeS002G002082P06LogDown = q11EdgeS002G002082P06LogY := by
  have hBridge1 : q11EdgeS002G002082P06LogDown = N3.frac (1083126664731) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083126664731 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-16384963045 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P06LogDown - (1 : Rat)) = N3.frac (-16384963045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083126664731 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2182638292507 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P06LogDown + (1 : Rat)) = N3.frac (2182638292507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16384963045 : Int) * 1099511627776 * (2182638292507 : Int) = (-16384963045 : Int) * 1099511627776 * (2182638292507 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P06LogDown - (1 : Rat)) / (q11EdgeS002G002082P06LogDown + (1 : Rat))) = N3.frac (-16384963045) (2182638292507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P06LogDown = ((q11EdgeS002G002082P06LogDown - (1 : Rat)) / (q11EdgeS002G002082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P06LogDown = N3.frac (-16384963045) (2182638292507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt23 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16384963045 : Int) * 2182638292507 = (-16384963045 : Int) * 2182638292507 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P06LogDown = q11EdgeS002G002082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P06LogH0 : Rat := ((154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212 : Rat) / 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687)
def q11EdgeS002G002082P06LogH1 : Rat := ((10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181 : Rat) / 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463)
def q11EdgeS002G002082P06LogH2 : Rat := ((6811592413427518372636687546913378327154729152038393371584767158812812020512 : Rat) / 34056591123603403364169438799598333269133509555633093052316876796871388084435)
def q11EdgeS002G002082P06LogH3 : Rat := ((204262492264306386052970960636476469478442085449309 : Rat) / 1429774774279779750468607771533699068211506313181263)
def q11EdgeS002G002082P06LogH4 : Rat := ((4764129570747497414258524 : Rat) / 42875189243260852431105441)
def q11EdgeS002G002082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P06LogP1 : Rat := ((268467013986015672025 : Rat) / 4763909915917872492345049)
def q11EdgeS002G002082P06LogP2 : Rat := ((72074537598567534451705728128912367600625 : Rat) / 22694837686980630959819170976725382035103274812401)
def q11EdgeS002G002082P06LogP3 : Rat := ((19349635893510242679166726745505145697069244655189096185015625 : Rat) / 108116162297153661473553773966978835775027014462327279531164688244036152649)
def q11EdgeS002G002082P06LogP4 : Rat := ((5194738970047325175959571729872394180410780349336099944606256280398670219500390625 : Rat) / 515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801)
def q11EdgeS002G002082P06LogP5 : Rat := ((1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625 : Rat) / 2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249)
def q11EdgeS002G002082P06LogP6 : Rat := ((374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625 : Rat) / 11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201)
theorem q11EdgeS002G002082P06LogH6_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 6 0 = q11EdgeS002G002082P06LogH6 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P06LogH5_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 5 1 = q11EdgeS002G002082P06LogH5 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4763909915917872492345049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH6)) = q11EdgeS002G002082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 5 0 q11EdgeS002G002082P06LogH6 q11EdgeS002G002082P06LogH5 q11EdgeS002G002082P06LogH6_exact hBridge32
theorem q11EdgeS002G002082P06LogH4_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 4 2 = q11EdgeS002G002082P06LogH4 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH4 = N3.frac (4764129570747497414258524) (42875189243260852431105441) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (1 : Int) * (4763909915917872492345049 : Int) = (24406092180546879275 : Int) * 4763909915917872492345049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH5) = N3.frac (24406092180546879275) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42875189243260852431105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4763909915917872492345049 + (24406092180546879275 : Int) * 9) * (42875189243260852431105441 : Int) = (4764129570747497414258524 : Int) * 9 * 4763909915917872492345049 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH5)) = N3.frac (4764129570747497414258524) (42875189243260852431105441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42875189243260852431105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42875189243260852431105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4764129570747497414258524 : Int) * 42875189243260852431105441 = (4764129570747497414258524 : Int) * 42875189243260852431105441 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH5)) = q11EdgeS002G002082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 4 1 q11EdgeS002G002082P06LogH5 q11EdgeS002G002082P06LogH4 q11EdgeS002G002082P06LogH5_exact hBridge32
theorem q11EdgeS002G002082P06LogH3_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 3 3 = q11EdgeS002G002082P06LogH3 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH3 = N3.frac (204262492264306386052970960636476469478442085449309) (1429774774279779750468607771533699068211506313181263) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH4 = N3.frac (4764129570747497414258524) (42875189243260852431105441) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42875189243260852431105441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204253539182825678638372538790528438315929473311609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (4764129570747497414258524 : Int) * (204253539182825678638372538790528438315929473311609 : Int) = (1279011640101059228345977992575880358944591100 : Int) * 4763909915917872492345049 * 42875189243260852431105441 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH4) = N3.frac (1279011640101059228345977992575880358944591100) (204253539182825678638372538790528438315929473311609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204253539182825678638372538790528438315929473311609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1429774774279779750468607771533699068211506313181263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204253539182825678638372538790528438315929473311609 + (1279011640101059228345977992575880358944591100 : Int) * 7) * (1429774774279779750468607771533699068211506313181263 : Int) = (204262492264306386052970960636476469478442085449309 : Int) * 7 * 204253539182825678638372538790528438315929473311609 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH4)) = N3.frac (204262492264306386052970960636476469478442085449309) (1429774774279779750468607771533699068211506313181263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1429774774279779750468607771533699068211506313181263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1429774774279779750468607771533699068211506313181263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (204262492264306386052970960636476469478442085449309 : Int) * 1429774774279779750468607771533699068211506313181263 = (204262492264306386052970960636476469478442085449309 : Int) * 1429774774279779750468607771533699068211506313181263 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH4)) = q11EdgeS002G002082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 3 2 q11EdgeS002G002082P06LogH4 q11EdgeS002G002082P06LogH3 q11EdgeS002G002082P06LogH4_exact hBridge32
theorem q11EdgeS002G002082P06LogH2_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 2 4 = q11EdgeS002G002082P06LogH2 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH2 = N3.frac (6811592413427518372636687546913378327154729152038393371584767158812812020512) (34056591123603403364169438799598333269133509555633093052316876796871388084435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH3 = N3.frac (204262492264306386052970960636476469478442085449309) (1429774774279779750468607771533699068211506313181263) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1429774774279779750468607771533699068211506313181263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6811318224720680672833887759919666653826701911126618610463375359374277616887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (204262492264306386052970960636476469478442085449309 : Int) * (6811318224720680672833887759919666653826701911126618610463375359374277616887 : Int) = (54837741367539960559957398742334665605448182354952224278359887706880725 : Int) * 4763909915917872492345049 * 1429774774279779750468607771533699068211506313181263 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH3) = N3.frac (54837741367539960559957398742334665605448182354952224278359887706880725) (6811318224720680672833887759919666653826701911126618610463375359374277616887) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6811318224720680672833887759919666653826701911126618610463375359374277616887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34056591123603403364169438799598333269133509555633093052316876796871388084435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6811318224720680672833887759919666653826701911126618610463375359374277616887 + (54837741367539960559957398742334665605448182354952224278359887706880725 : Int) * 5) * (34056591123603403364169438799598333269133509555633093052316876796871388084435 : Int) = (6811592413427518372636687546913378327154729152038393371584767158812812020512 : Int) * 5 * 6811318224720680672833887759919666653826701911126618610463375359374277616887 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH3)) = N3.frac (6811592413427518372636687546913378327154729152038393371584767158812812020512) (34056591123603403364169438799598333269133509555633093052316876796871388084435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34056591123603403364169438799598333269133509555633093052316876796871388084435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34056591123603403364169438799598333269133509555633093052316876796871388084435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6811592413427518372636687546913378327154729152038393371584767158812812020512 : Int) * 34056591123603403364169438799598333269133509555633093052316876796871388084435 = (6811592413427518372636687546913378327154729152038393371584767158812812020512 : Int) * 34056591123603403364169438799598333269133509555633093052316876796871388084435 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH3)) = q11EdgeS002G002082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 2 3 q11EdgeS002G002082P06LogH3 q11EdgeS002G002082P06LogH2 q11EdgeS002G002082P06LogH3_exact hBridge32
theorem q11EdgeS002G002082P06LogH1_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 1 5 = q11EdgeS002G002082P06LogH1 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH1 = N3.frac (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181) (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH2 = N3.frac (6811592413427518372636687546913378327154729152038393371584767158812812020512) (34056591123603403364169438799598333269133509555633093052316876796871388084435) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34056591123603403364169438799598333269133509555633093052316876796871388084435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (6811592413427518372636687546913378327154729152038393371584767158812812020512 : Int) * (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) = (365737575144536764118103720351505978393982073996862180158471270862286399725463223248227552915360 : Int) * 4763909915917872492345049 * 34056591123603403364169438799598333269133509555633093052316876796871388084435 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH2) = N3.frac (365737575144536764118103720351505978393982073996862180158471270862286399725463223248227552915360) (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 + (365737575144536764118103720351505978393982073996862180158471270862286399725463223248227552915360 : Int) * 3) * (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) = (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181 : Int) * 3 * 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH2)) = N3.frac (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181) (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181 : Int) * 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 = (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181 : Int) * 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH2)) = q11EdgeS002G002082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 1 4 q11EdgeS002G002082P06LogH2 q11EdgeS002G002082P06LogH1 q11EdgeS002G002082P06LogH2_exact hBridge32
theorem q11EdgeS002G002082P06LogH0_exact : hsum (q11EdgeS002G002082P06LogY ^ 2) 0 6 = q11EdgeS002G002082P06LogH0 := by
  have hBridge1 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt2 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge6 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge8 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P06LogH0 = N3.frac (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212) (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P06LogH1 = N3.frac (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181) (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463) := rfl
  have hInt19 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (268467013986015672025 : Int) * (10816534547981468002744736357957139166440500720472425027964557883984773478337256028521123924163996181 : Int) * (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) = (2903882731773162475361531951465637698562150601993858541198201164408895633070081738703415229879885149849345183718248536525 : Int) * 4763909915917872492345049 * 32448506431218970397941854762710362981386320215195284497353198238141733575812591695893627089833242463 := rfl
  have hBridge23 : ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH1) = N3.frac (2903882731773162475361531951465637698562150601993858541198201164408895633070081738703415229879885149849345183718248536525) (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 + (2903882731773162475361531951465637698562150601993858541198201164408895633070081738703415229879885149849345183718248536525 : Int) * 1) * (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) = (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212 : Int) * 1 * 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH1)) = N3.frac (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212) (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212 : Int) * 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 = (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212 : Int) * 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P06LogY ^ 2) * q11EdgeS002G002082P06LogH1)) = q11EdgeS002G002082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 0 5 q11EdgeS002G002082P06LogH1 q11EdgeS002G002082P06LogH0 q11EdgeS002G002082P06LogH1_exact hBridge32
theorem q11EdgeS002G002082P06LogP0_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P06LogP0 := by
  have hBridge1 : q11EdgeS002G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P06LogP1_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P06LogP1 := by
  have hBridge1 : q11EdgeS002G002082P06LogP1 = N3.frac (268467013986015672025) (4763909915917872492345049) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (268467013986015672025 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 1 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP0 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (268467013986015672025 : Int) * 4763909915917872492345049 = (268467013986015672025 : Int) * 4763909915917872492345049 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP0 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 0 q11EdgeS002G002082P06LogP0 q11EdgeS002G002082P06LogP1 q11EdgeS002G002082P06LogP0_exact hBridge19
theorem q11EdgeS002G002082P06LogP2_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P06LogP2 := by
  have hBridge1 : q11EdgeS002G002082P06LogP2 = N3.frac (72074537598567534451705728128912367600625) (22694837686980630959819170976725382035103274812401) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP1 = N3.frac (268467013986015672025) (4763909915917872492345049) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22694837686980630959819170976725382035103274812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268467013986015672025 : Int) * (268467013986015672025 : Int) * (22694837686980630959819170976725382035103274812401 : Int) = (72074537598567534451705728128912367600625 : Int) * 4763909915917872492345049 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP1 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (72074537598567534451705728128912367600625) (22694837686980630959819170976725382035103274812401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22694837686980630959819170976725382035103274812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22694837686980630959819170976725382035103274812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72074537598567534451705728128912367600625 : Int) * 22694837686980630959819170976725382035103274812401 = (72074537598567534451705728128912367600625 : Int) * 22694837686980630959819170976725382035103274812401 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP1 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 1 q11EdgeS002G002082P06LogP1 q11EdgeS002G002082P06LogP2 q11EdgeS002G002082P06LogP1_exact hBridge19
theorem q11EdgeS002G002082P06LogP3_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P06LogP3 := by
  have hBridge1 : q11EdgeS002G002082P06LogP3 = N3.frac (19349635893510242679166726745505145697069244655189096185015625) (108116162297153661473553773966978835775027014462327279531164688244036152649) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP2 = N3.frac (72074537598567534451705728128912367600625) (22694837686980630959819170976725382035103274812401) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (22694837686980630959819170976725382035103274812401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108116162297153661473553773966978835775027014462327279531164688244036152649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72074537598567534451705728128912367600625 : Int) * (268467013986015672025 : Int) * (108116162297153661473553773966978835775027014462327279531164688244036152649 : Int) = (19349635893510242679166726745505145697069244655189096185015625 : Int) * 22694837686980630959819170976725382035103274812401 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP2 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (19349635893510242679166726745505145697069244655189096185015625) (108116162297153661473553773966978835775027014462327279531164688244036152649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108116162297153661473553773966978835775027014462327279531164688244036152649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108116162297153661473553773966978835775027014462327279531164688244036152649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19349635893510242679166726745505145697069244655189096185015625 : Int) * 108116162297153661473553773966978835775027014462327279531164688244036152649 = (19349635893510242679166726745505145697069244655189096185015625 : Int) * 108116162297153661473553773966978835775027014462327279531164688244036152649 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP2 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 2 q11EdgeS002G002082P06LogP2 q11EdgeS002G002082P06LogP3 q11EdgeS002G002082P06LogP2_exact hBridge19
theorem q11EdgeS002G002082P06LogP4_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P06LogP4 := by
  have hBridge1 : q11EdgeS002G002082P06LogP4 = N3.frac (5194738970047325175959571729872394180410780349336099944606256280398670219500390625) (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP3 = N3.frac (19349635893510242679166726745505145697069244655189096185015625) (108116162297153661473553773966978835775027014462327279531164688244036152649) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (108116162297153661473553773966978835775027014462327279531164688244036152649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19349635893510242679166726745505145697069244655189096185015625 : Int) * (268467013986015672025 : Int) * (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 : Int) = (5194738970047325175959571729872394180410780349336099944606256280398670219500390625 : Int) * 108116162297153661473553773966978835775027014462327279531164688244036152649 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP3 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (5194738970047325175959571729872394180410780349336099944606256280398670219500390625) (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5194738970047325175959571729872394180410780349336099944606256280398670219500390625 : Int) * 515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 = (5194738970047325175959571729872394180410780349336099944606256280398670219500390625 : Int) * 515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP3 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 3 q11EdgeS002G002082P06LogP3 q11EdgeS002G002082P06LogP4 q11EdgeS002G002082P06LogP3_exact hBridge19
theorem q11EdgeS002G002082P06LogP5_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P06LogP5 := by
  have hBridge1 : q11EdgeS002G002082P06LogP5 = N3.frac (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625) (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP4 = N3.frac (5194738970047325175959571729872394180410780349336099944606256280398670219500390625) (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5194738970047325175959571729872394180410780349336099944606256280398670219500390625 : Int) * (268467013986015672025 : Int) * (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 : Int) = (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625 : Int) * 515055657638396355522886583535085126688671749447544198370685686319710056758930026918946461743384801 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP4 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625) (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625 : Int) * 2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 = (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625 : Int) * 2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP4 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 4 q11EdgeS002G002082P06LogP4 q11EdgeS002G002082P06LogP5 q11EdgeS002G002082P06LogP4_exact hBridge19
theorem q11EdgeS002G002082P06LogP6_exact : (q11EdgeS002G002082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P06LogP6 := by
  have hBridge1 : q11EdgeS002G002082P06LogP6 = N3.frac (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625) (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201) := rfl
  have hBridge2 : q11EdgeS002G002082P06LogP5 = N3.frac (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625) (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249) := rfl
  have hBridge3 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hInt4 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge8 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge10 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge9.trans hBridge8
  have hInt11 : (2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1394616059725395895175235310505563030234785828678793961903205934184624503337995874823985046859384765625 : Int) * (268467013986015672025 : Int) * (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 : Int) = (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625 : Int) * 2453678754673157302948317542063248680940725712801616013733052901520815888073688823924096132889811556857540744486887274200249 * 4763909915917872492345049 := rfl
  have hBridge15 : (q11EdgeS002G002082P06LogP5 * (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625) (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625 : Int) * 11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 = (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625 : Int) * 11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 := rfl
  have hBridge19 : (q11EdgeS002G002082P06LogP5 * (q11EdgeS002G002082P06LogY ^ 2)) = q11EdgeS002G002082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06LogY ^ 2) 5 q11EdgeS002G002082P06LogP5 q11EdgeS002G002082P06LogP6 q11EdgeS002G002082P06LogP5_exact hBridge19
def q11EdgeS002G002082P06LogPositive : QI := ⟨((186403777621 : Rat) / 274877906944), ((372807555243 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P06LogPositive_exact : logPos q11EdgeS002G002082P06LogArgument q11EdgeS002G002082P06LogK = q11EdgeS002G002082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P06LogArgument q11EdgeS002G002082P06LogK q11EdgeS002G002082P06LogDown q11EdgeS002G002082P06LogUp q11EdgeS002G002082P06LogY q11EdgeS002G002082P06LogH0 q11EdgeS002G002082P06LogP6 q11EdgeS002G002082P06LogPositive
    q11EdgeS002G002082P06LogDown_exact q11EdgeS002G002082P06LogUp_exact q11EdgeS002G002082P06LogY_exact q11EdgeS002G002082P06LogH0_exact q11EdgeS002G002082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06LogDown = N3.frac (1083126664731) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P06LogUp = N3.frac (270781666183) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G002082P06LogY = N3.frac (-16384963045) (2182638292507) := rfl
  have hBridge7 : q11EdgeS002G002082P06LogH0 = N3.frac (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212) (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687) := rfl
  have hBridge8 : q11EdgeS002G002082P06LogP6 = N3.frac (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625) (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083126664731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083126664730 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2182638292507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182638292506 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16384963045 : Int) * 1 < (0 : Int) * 2182638292507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16384963044 rfl
  have hBridge16 : q11EdgeS002G002082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P06LogY) = N3.frac (16384963045) (2182638292507) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16384963045) (2182638292507))
  have hInt18 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16384963045 : Int) * (154584665427140683248219366681936132536964282057103802723723530996975809844275465988956759787288007967174916247857616523152212 : Int) * (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) = (-2532864030347389235038124885136827800668381857990602387357180400182360651057400715029210887217656071313826575772117107153630380530005540 : Int) * 2182638292507 * 154581761544408910085744005149984666899265719906501808865182332795811400948642395907218056372058128082025066902673898274615687 := rfl
  have hBridge22 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0) = N3.frac (-2532864030347389235038124885136827800668381857990602387357180400182360651057400715029210887217656071313826575772117107153630380530005540) (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2532864030347389235038124885136827800668381857990602387357180400182360651057400715029210887217656071313826575772117107153630380530005540 : Int) * (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) = (-5065728060694778470076249770273655601336763715981204774714360800364721302114801430058421774435312142627653151544234214307260761060011080 : Int) * 1 * 337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) = N3.frac (-5065728060694778470076249770273655601336763715981204774714360800364721302114801430058421774435312142627653151544234214307260761060011080) (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25513087195651993589987415795494656348496690004418157148572512569475162650766439555067716640981971986175483339861742788092071823751196129361020915521930727312907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16384963045 : Int) * (374408409211419927567150305923942126436013913878073293791257038486922578134780732001413024518253453612656213480781494140625 : Int) * (25513087195651993589987415795494656348496690004418157148572512569475162650766439555067716640981971986175483339861742788092071823751196129361020915521930727312907 : Int) = (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 2182638292507 * 11689104549864470893836095610989929372010117658473219664253278939403281681493094478592936616698628469544544536838291073065741966606560823726029717201 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) = N3.frac (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125) (25513087195651993589987415795494656348496690004418157148572512569475162650766439555067716640981971986175483339861742788092071823751196129361020915521930727312907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2182638292507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16384963045 : Int) * (-16384963045 : Int) * (4763909915917872492345049 : Int) = (268467013986015672025 : Int) * 2182638292507 * 2182638292507 := rfl
  have hBridge37 : (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) = N3.frac (268467013986015672025) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P06LogY ^ 2) = (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogY) := pow_two q11EdgeS002G002082P06LogY
  have hBridge39 : (q11EdgeS002G002082P06LogY ^ 2) = N3.frac (268467013986015672025) (4763909915917872492345049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4763909915917872492345049 - (268467013986015672025 : Int) * 1) * (4763909915917872492345049 : Int) = (4763641448903886476673024 : Int) * 1 * 4763909915917872492345049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2)) = N3.frac (4763641448903886476673024) (4763909915917872492345049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25513087195651993589987415795494656348496690004418157148572512569475162650766439555067716640981971986175483339861742788092071823751196129361020915521930727312907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4763909915917872492345049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25511649422382164274042291134909280929985123098813151717525976170555227640991459155091050529735207366653799418432561494487708193085931174719847586420989815160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4763641448903886476673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 4763909915917872492345049 * (25511649422382164274042291134909280929985123098813151717525976170555227640991459155091050529735207366653799418432561494487708193085931174719847586420989815160832 : Int) = (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 25513087195651993589987415795494656348496690004418157148572512569475162650766439555067716640981971986175483339861742788092071823751196129361020915521930727312907 * (4763641448903886476673024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))) = N3.frac (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125) (25511649422382164274042291134909280929985123098813151717525976170555227640991459155091050529735207366653799418432561494487708193085931174719847586420989815160832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25511649422382164274042291134909280929985123098813151717525976170555227640991459155091050529735207366653799418432561494487708193085931174719847586420989815160832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * (12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 : Int) = (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 1 * 25511649422382164274042291134909280929985123098813151717525976170555227640991459155091050529735207366653799418432561494487708193085931174719847586420989815160832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2)))) = N3.frac (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125) (12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G002082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G002082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((270781666183 : Int) * 1099511627776 - (1083126664731 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083126664731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083126664731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083126664731 : Int) = (1 : Int) * 1099511627776 * (1083126664731 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) / q11EdgeS002G002082P06LogDown) = N3.frac (1) (1083126664731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5065728060694778470076249770273655601336763715981204774714360800364721302114801430058421774435312142627653151544234214307260761060011080 : Int) * 12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 - (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309) * (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) = (-4021885359800191580966387647380526849693120856142553569962599702942134883367941906379884318434342189957723220535428787357368310707406278017745107840152318449945 : Int) * 337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 * 12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) = N3.frac (-4021885359800191580966387647380526849693120856142553569962599702942134883367941906379884318434342189957723220535428787357368310707406278017745107840152318449945) (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4021885359800191580966387647380526849693120856142553569962599702942134883367941906379884318434342189957723220535428787357368310707406278017745107840152318449945 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) * (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Int) = (86618927602795758458263785437782544682142228025290842561841696005714986004540413542262594083264201327444413693794422625472830465805188119343164984151605762600378626698339450131 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogK : Rat) * L2.lo)) = N3.frac (86618927602795758458263785437782544682142228025290842561841696005714986004540413542262594083264201327444413693794422625472830465805188119343164984151605762600378626698339450131) (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5065728060694778470076249770273655601336763715981204774714360800364721302114801430058421774435312142627653151544234214307260761060011080 : Int) * 12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 + (6134667948666353105164334518524236322372805535998043554571174519704369158514507323021201294513261765386993802172235599214024658203125 : Int) * 337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309) * (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) = (-4021885359800191580966387389724473005706290439240503791944674163284302371450112614390554490850837532348415653644974417800374164453666586783849940851116673918695 : Int) * 337396072070012898762145186363273947798244493068805227789008442216672823648148399002679903756428223782301898863224596482744596455316757309 * 12755824711191082137021145567454640464992561549406575858762988085277613820495729577545525264867603683326899709216280747243854096542965587359923793210494907580416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) = N3.frac (-4021885359800191580966387389724473005706290439240503791944674163284302371450112614390554490850837532348415653644974417800374164453666586783849940851116673918695) (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083126664731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4021885359800191580966387389724473005706290439240503791944674163284302371450112614390554490850837532348415653644974417800374164453666586783849940851116673918695 : Int) * 1083126664731 + (1 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) * (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) = (-4021885359552877644695101728287617972834339628568329489405134172901774943595005965046422602266940921704740044741916313614134297744984403087414229198777650308839 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 * 1083126664731 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) / q11EdgeS002G002082P06LogDown)) = N3.frac (-4021885359552877644695101728287617972834339628568329489405134172901774943595005965046422602266940921704740044741916313614134297744984403087414229198777650308839) (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4021885359552877644695101728287617972834339628568329489405134172901774943595005965046422602266940921704740044741916313614134297744984403087414229198777650308839 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736) * (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Int) = (86618927602913686932947145651075582860460359130947834296500084774186655217266510025075614601756810155694077621995970320200298435154078314532856439357893597471510714242504295149 : Int) * 267872318935012724877444056916547449764843792537538093034022749790829890230410321128456030562219677349864893893541895692120936027402277334558399657420393059188736 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) / q11EdgeS002G002082P06LogDown)) + ((q11EdgeS002G002082P06LogK : Rat) * L2.hi)) = N3.frac (86618927602913686932947145651075582860460359130947834296500084774186655217266510025075614601756810155694077621995970320200298435154078314532856439357893597471510714242504295149) (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745615110484 : Int) * 127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 ≤ (86618927602795758458263785437782544682142228025290842561841696005714986004540413542262594083264201327444413693794422625472830465805188119343164984151605762600378626698339450131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75755776330058072094912224762507216294422669806641406856424545645342333069990510308470687285623650941277230322000566031249296885126099609246440985610282723010661329732586438656 rfl
  have hInt115 : (86618927602795758458263785437782544682142228025290842561841696005714986004540413542262594083264201327444413693794422625472830465805188119343164984151605762600378626698339450131 : Int) * 1099511627776 < ((745615110484 : Int)+1) * 127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51975698992194547113158557382300336884766913274383761101845884819797957300192633845341735734843953385860189327858812636639790804942277568258289075644406044989338670267413561343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogK : Rat) * L2.lo))) = N3.frac (745615110484) 1099511627776 := root129_rdn_cert (745615110484 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745615110486 : Int)-1) * 127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 < (86618927602913686932947145651075582860460359130947834296500084774186655217266510025075614601756810155694077621995970320200298435154078314532856439357893597471510714242504295149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77688030168047647186024403348781745070330710815239149013875119004496800951979963889754106838772045235973908704439827041059742567161739440805438113900730722600284365948530458623 rfl
  have hInt119 : (86618927602913686932947145651075582860460359130947834296500084774186655217266510025075614601756810155694077621995970320200298435154078314532856439357893597471510714242504295149 : Int) * 1099511627776 ≤ (745615110486 : Int) * 127731475322252619208070782144807553179189583081025167958270430465140290370183144153812423020467604327137419649859378667889087690068377177504730061254688768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50043445154204972022046378796025808108858872265786018944395311460643489418203180264058316181695559091163510945419551626829345122906637736699291947353958045399715634051469541376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) / q11EdgeS002G002082P06LogDown)) + ((q11EdgeS002G002082P06LogK : Rat) * L2.hi))) = N3.frac (745615110486) 1099511627776 := root129_rup_cert (745615110486 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P06LogPositive.lo = N3.frac (186403777621) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G002082P06LogPositive.hi = N3.frac (372807555243) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745615110484 : Int) * 274877906944 = (186403777621 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogK : Rat) * L2.lo))) = q11EdgeS002G002082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745615110486 : Int) * 549755813888 = (372807555243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P06LogY * q11EdgeS002G002082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P06LogY) * q11EdgeS002G002082P06LogP6) / ((1 : Rat) - (q11EdgeS002G002082P06LogY ^ 2))))) + ((q11EdgeS002G002082P06LogUp - q11EdgeS002G002082P06LogDown) / q11EdgeS002G002082P06LogDown)) + ((q11EdgeS002G002082P06LogK : Rat) * L2.hi))) = q11EdgeS002G002082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P06LogValue : QI := ⟨((186403777621 : Rat) / 274877906944), ((372807555243 : Rat) / 549755813888)⟩
theorem q11EdgeS002G002082P06LogValue_exact : logI q11EdgeS002G002082P06LogArgument = q11EdgeS002G002082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P06LogArgument q11EdgeS002G002082P06LogK q11EdgeS002G002082P06LogPositive q11EdgeS002G002082P06LogValue q11EdgeS002G002082P06LogK_exact q11EdgeS002G002082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06LogArgument = N3.frac (79441879564446022860291342922129613926561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (79441879564446022860291342922129613926561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79441879564446022860291342922129613926560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P06LogPositive.lo = N3.frac (186403777621) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G002082P06LogPositive.hi = N3.frac (372807555243) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G002082P06LogValue.lo = N3.frac (186403777621) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G002082P06LogValue.hi = N3.frac (372807555243) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (186403777621 : Int) * 274877906944 = (186403777621 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G002082P06LogPositive.lo = q11EdgeS002G002082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372807555243 : Int) * 549755813888 = (372807555243 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G002082P06LogPositive.hi = q11EdgeS002G002082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P06AtanMagnitude : Rat := ((280356469061914121169 : Rat) / 29019473110000000000)
def q11EdgeS002G002082P06AtanReduced : Rat := ((29019473110000000000 : Rat) / 280356469061914121169)
def q11EdgeS002G002082P06AtanRatio : Rat := ((29019473110000000000 : Rat) / 280356469061914121169)
def q11EdgeS002G002082P06AtanDown : Rat := ((14226195771 : Rat) / 137438953472)
def q11EdgeS002G002082P06AtanUp : Rat := ((113809566169 : Rat) / 1099511627776)
def q11EdgeS002G002082P06AtanIndex : Nat := 0
theorem q11EdgeS002G002082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P06AtanArgument = q11EdgeS002G002082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P06AtanArgument = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (280356469061914121169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280356469061914121169 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P06AtanMagnitude = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280356469061914121169 : Int) * 29019473110000000000 = (280356469061914121169 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P06AtanArgument = q11EdgeS002G002082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P06AtanMagnitude = q11EdgeS002G002082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P06AtanMagnitude = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (280356469061914121169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251336995951914121168 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (280356469061914121169 : Int) = (29019473110000000000 : Int) * 1 * (280356469061914121169 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P06AtanMagnitude) = N3.frac (29019473110000000000) (280356469061914121169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P06AtanReduced = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hInt14 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 280356469061914121169 = (29019473110000000000 : Int) * 280356469061914121169 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P06AtanMagnitude) = q11EdgeS002G002082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P06AtanIndex_exact : atIdx q11EdgeS002G002082P06AtanReduced = q11EdgeS002G002082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P06AtanReduced = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (280356469061914121169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280356469061914121168 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 280356469061914121169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48200684181914121168 rfl
  have hBridge13 : q11EdgeS002G002082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P06AtanIndex]
theorem q11EdgeS002G002082P06AtanRatio_exact : (q11EdgeS002G002082P06AtanReduced - (q11EdgeS002G002082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P06AtanReduced * ((q11EdgeS002G002082P06AtanIndex : Rat) / 4)) = q11EdgeS002G002082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P06AtanReduced = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 280356469061914121169) * (280356469061914121169 : Int) = (29019473110000000000 : Int) * 280356469061914121169 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P06AtanReduced - ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (280356469061914121169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 280356469061914121169 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P06AtanReduced * ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P06AtanReduced * ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (280356469061914121169 : Int) = (29019473110000000000 : Int) * 280356469061914121169 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P06AtanReduced - ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P06AtanReduced * ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (280356469061914121169) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P06AtanRatio = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hInt35 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (280356469061914121169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 280356469061914121169 = (29019473110000000000 : Int) * 280356469061914121169 := rfl
  have hBridge38 : ((q11EdgeS002G002082P06AtanReduced - ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P06AtanReduced * ((q11EdgeS002G002082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P06AtanDown_exact : rdn q11EdgeS002G002082P06AtanRatio = q11EdgeS002G002082P06AtanDown := by
  have hBridge1 : q11EdgeS002G002082P06AtanRatio = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hInt2 : 0 < (280356469061914121169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113809566168 : Int) * 280356469061914121169 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49201041443124989608 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((113809566168 : Int)+1) * 280356469061914121169 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231155427618789131560 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P06AtanRatio) = N3.frac (113809566168) 1099511627776 := root129_rdn_cert (113809566168 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113809566168 : Int) * 137438953472 = (14226195771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P06AtanRatio) = q11EdgeS002G002082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P06AtanUp_exact : rup q11EdgeS002G002082P06AtanRatio = q11EdgeS002G002082P06AtanUp := by
  have hBridge1 : q11EdgeS002G002082P06AtanRatio = N3.frac (29019473110000000000) (280356469061914121169) := rfl
  have hInt2 : 0 < (280356469061914121169 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113809566169 : Int)-1) * 280356469061914121169 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49201041443124989607 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (113809566169 : Int) * 280356469061914121169 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231155427618789131561 rfl
  have hBridge5 : (rup q11EdgeS002G002082P06AtanRatio) = N3.frac (113809566169) 1099511627776 := root129_rup_cert (113809566169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P06AtanUp = N3.frac (113809566169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113809566169 : Int) * 1099511627776 = (113809566169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P06AtanRatio) = q11EdgeS002G002082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P06AtanH0 : Rat := ((922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213 : Rat) / (385 * 2 ^ 370))
def q11EdgeS002G002082P06AtanH1 : Rat := ((48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS002G002082P06AtanH2 : Rat := ((515040051527918091430525857942443551371161896780177356443998471952453 : Rat) / (385 * 2 ^ 222))
def q11EdgeS002G002082P06AtanH3 : Rat := ((3892510514356971249369453438752991036895062551 : Rat) / (77 * 2 ^ 148))
def q11EdgeS002G002082P06AtanH4 : Rat := ((205962663431231024842655 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G002082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P06AtanP1 : Rat := ((202384646114818284441 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G002082P06AtanP2 : Rat := ((40959544983020231715021424213974382682481 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G002082P06AtanP3 : Rat := ((8289583016412530292916935302274092830071483104650488045578121 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G002082P06AtanP4 : Rat := ((1677684325216057833972006933124310997507656367538056202304045390236824869264315361 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G002082P06AtanP5 : Rat := ((339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G002082P06AtanP6 : Rat := ((68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G002082P06AtanH6_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 6 0 = q11EdgeS002G002082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P06AtanH5_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 5 1 = q11EdgeS002G002082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-202384646114818284441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH6)) = q11EdgeS002G002082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 5 0 q11EdgeS002G002082P06AtanH6 q11EdgeS002G002082P06AtanH5 q11EdgeS002G002082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a511cfc336f4ad48 : q11EdgeS002G002082P06AtanH4 = N3.frac (205962663431231024842655) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanH4_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 4 2 = q11EdgeS002G002082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH4 = N3.frac (205962663431231024842655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a511cfc336f4ad48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-202384646114818284441 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-202384646114818284441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH5) = N3.frac (-202384646114818284441) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-202384646114818284441 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205962663431231024842655 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH5)) = N3.frac (205962663431231024842655) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (205962663431231024842655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205962663431231024842655 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH5)) = q11EdgeS002G002082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 4 1 q11EdgeS002G002082P06AtanH5 q11EdgeS002G002082P06AtanH4 q11EdgeS002G002082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e578ebdd9ffd5a9a : q11EdgeS002G002082P06AtanH3 = N3.frac (3892510514356971249369453438752991036895062551) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanH3_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 3 3 = q11EdgeS002G002082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH3 = N3.frac (3892510514356971249369453438752991036895062551) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e578ebdd9ffd5a9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH4 = N3.frac (205962663431231024842655) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_a511cfc336f4ad48
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-202384646114818284441 : Int) * (205962663431231024842655 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-4631520083488346220118996747588655451070095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH4) = N3.frac (-4631520083488346220118996747588655451070095) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-4631520083488346220118996747588655451070095 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3892510514356971249369453438752991036895062551 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH4)) = N3.frac (3892510514356971249369453438752991036895062551) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3892510514356971249369453438752991036895062551 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3892510514356971249369453438752991036895062551 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH4)) = q11EdgeS002G002082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 3 2 q11EdgeS002G002082P06AtanH4 q11EdgeS002G002082P06AtanH3 q11EdgeS002G002082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78df558609c24472 : q11EdgeS002G002082P06AtanH2 = N3.frac (515040051527918091430525857942443551371161896780177356443998471952453) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanH2_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 2 4 = q11EdgeS002G002082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH2 = N3.frac (515040051527918091430525857942443551371161896780177356443998471952453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_78df558609c24472
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH3 = N3.frac (3892510514356971249369453438752991036895062551) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e578ebdd9ffd5a9a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-202384646114818284441 : Int) * (3892510514356971249369453438752991036895062551 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-787784362946344923362836496536867819270626670745732763449205068991 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH3) = N3.frac (-787784362946344923362836496536867819270626670745732763449205068991) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-787784362946344923362836496536867819270626670745732763449205068991 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (515040051527918091430525857942443551371161896780177356443998471952453 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH3)) = N3.frac (515040051527918091430525857942443551371161896780177356443998471952453) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (515040051527918091430525857942443551371161896780177356443998471952453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (515040051527918091430525857942443551371161896780177356443998471952453 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH3)) = q11EdgeS002G002082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 2 3 q11EdgeS002G002082P06AtanH3 q11EdgeS002G002082P06AtanH2 q11EdgeS002G002082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c196eb437c43a712 : q11EdgeS002G002082P06AtanH1 = N3.frac (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanH1_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 1 5 = q11EdgeS002G002082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH1 = N3.frac (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c196eb437c43a712
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH2 = N3.frac (515040051527918091430525857942443551371161896780177356443998471952453) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_78df558609c24472
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-202384646114818284441 : Int) * (515040051527918091430525857942443551371161896780177356443998471952453 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-104236198563435477186002405427947689066676457776464996330301935333252590076644109181683773 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH2) = N3.frac (-104236198563435477186002405427947689066676457776464996330301935333252590076644109181683773) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-104236198563435477186002405427947689066676457776464996330301935333252590076644109181683773 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH2)) = N3.frac (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH2)) = q11EdgeS002G002082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 1 4 q11EdgeS002G002082P06AtanH2 q11EdgeS002G002082P06AtanH1 q11EdgeS002G002082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_03260a0f4acba003 : q11EdgeS002G002082P06AtanH0 = N3.frac (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanH0_exact : hsum (-q11EdgeS002G002082P06AtanDown ^ 2) 0 6 = q11EdgeS002G002082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge8 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (-202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P06AtanH0 = N3.frac (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03260a0f4acba003
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P06AtanH1 = N3.frac (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c196eb437c43a712
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-202384646114818284441 : Int) * (48703469584858265019276467161066818933100928849257196041941223756590042255325357164992948041 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-3285611485498451916719433147392059628879564981565310527558730423164657554685615348186939129248085387310223910027 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH1) = N3.frac (-3285611485498451916719433147392059628879564981565310527558730423164657554685615348186939129248085387310223910027) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-3285611485498451916719433147392059628879564981565310527558730423164657554685615348186939129248085387310223910027 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH1)) = N3.frac (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P06AtanDown ^ 2)) * q11EdgeS002G002082P06AtanH1)) = q11EdgeS002G002082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P06AtanDown ^ 2) 0 5 q11EdgeS002G002082P06AtanH1 q11EdgeS002G002082P06AtanH0 q11EdgeS002G002082P06AtanH1_exact hBridge33
theorem q11EdgeS002G002082P06AtanP0_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8ce78ab35d89b01e : q11EdgeS002G002082P06AtanP1 = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP1_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP1 = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8ce78ab35d89b01e
  have hBridge2 : q11EdgeS002G002082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP0 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (202384646114818284441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (202384646114818284441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP0 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 0 q11EdgeS002G002082P06AtanP0 q11EdgeS002G002082P06AtanP1 q11EdgeS002G002082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4cd437d3f22d2726 : q11EdgeS002G002082P06AtanP2 = N3.frac (40959544983020231715021424213974382682481) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP2_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP2 = N3.frac (40959544983020231715021424213974382682481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4cd437d3f22d2726
  have hBridge2 : q11EdgeS002G002082P06AtanP1 = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_8ce78ab35d89b01e
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (202384646114818284441 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (40959544983020231715021424213974382682481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP1 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (40959544983020231715021424213974382682481) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40959544983020231715021424213974382682481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (40959544983020231715021424213974382682481 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP1 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 1 q11EdgeS002G002082P06AtanP1 q11EdgeS002G002082P06AtanP2 q11EdgeS002G002082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9ad60904b455cfd2 : q11EdgeS002G002082P06AtanP3 = N3.frac (8289583016412530292916935302274092830071483104650488045578121) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP3_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP3 = N3.frac (8289583016412530292916935302274092830071483104650488045578121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9ad60904b455cfd2
  have hBridge2 : q11EdgeS002G002082P06AtanP2 = N3.frac (40959544983020231715021424213974382682481) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4cd437d3f22d2726
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40959544983020231715021424213974382682481 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (8289583016412530292916935302274092830071483104650488045578121 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP2 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (8289583016412530292916935302274092830071483104650488045578121) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8289583016412530292916935302274092830071483104650488045578121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (8289583016412530292916935302274092830071483104650488045578121 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP2 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 2 q11EdgeS002G002082P06AtanP2 q11EdgeS002G002082P06AtanP3 q11EdgeS002G002082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_27acabce0f4246ce : q11EdgeS002G002082P06AtanP4 = N3.frac (1677684325216057833972006933124310997507656367538056202304045390236824869264315361) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP4_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP4 = N3.frac (1677684325216057833972006933124310997507656367538056202304045390236824869264315361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_27acabce0f4246ce
  have hBridge2 : q11EdgeS002G002082P06AtanP3 = N3.frac (8289583016412530292916935302274092830071483104650488045578121) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9ad60904b455cfd2
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8289583016412530292916935302274092830071483104650488045578121 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1677684325216057833972006933124310997507656367538056202304045390236824869264315361 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP3 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (1677684325216057833972006933124310997507656367538056202304045390236824869264315361) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1677684325216057833972006933124310997507656367538056202304045390236824869264315361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1677684325216057833972006933124310997507656367538056202304045390236824869264315361 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP3 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 3 q11EdgeS002G002082P06AtanP3 q11EdgeS002G002082P06AtanP4 q11EdgeS002G002082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_12034ddb7f55b4ce : q11EdgeS002G002082P06AtanP5 = N3.frac (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP5_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP5 = N3.frac (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_12034ddb7f55b4ce
  have hBridge2 : q11EdgeS002G002082P06AtanP4 = N3.frac (1677684325216057833972006933124310997507656367538056202304045390236824869264315361) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_27acabce0f4246ce
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1677684325216057833972006933124310997507656367538056202304045390236824869264315361 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP4 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP4 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 4 q11EdgeS002G002082P06AtanP4 q11EdgeS002G002082P06AtanP5 q11EdgeS002G002082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39cdccdf7214f2e1 : q11EdgeS002G002082P06AtanP6 = N3.frac (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanP6_exact : (q11EdgeS002G002082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P06AtanP6 = N3.frac (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_39cdccdf7214f2e1
  have hBridge2 : q11EdgeS002G002082P06AtanP5 = N3.frac (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_12034ddb7f55b4ce
  have hBridge3 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14226195771 : Int) * (14226195771 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (202384646114818284441 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P06AtanDown ^ 2) = (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanDown) := pow_two q11EdgeS002G002082P06AtanDown
  have hBridge10 : (q11EdgeS002G002082P06AtanDown ^ 2) = N3.frac (202384646114818284441) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339537548451229574298815874231613600103585121157813926914677986599401780511241346960240005530423598201 : Int) * (202384646114818284441 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P06AtanP5 * (q11EdgeS002G002082P06AtanDown ^ 2)) = N3.frac (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P06AtanP5 * (q11EdgeS002G002082P06AtanDown ^ 2)) = q11EdgeS002G002082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P06AtanDown ^ 2) 5 q11EdgeS002G002082P06AtanP5 q11EdgeS002G002082P06AtanP6 q11EdgeS002G002082P06AtanP5_exact hBridge19
def q11EdgeS002G002082P06AtanSeries : QI := ⟨((3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Rat) / (5005 * 2 ^ 481)), ((3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G002082P06AtanShifted : QI := ⟨((3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Rat) / (5005 * 2 ^ 481)), ((3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS002G002082P06AtanPositive : QI := ⟨((874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Rat) / (95462799072265625 * 2 ^ 481)), ((874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS002G002082P06AtanValue : QI := ⟨((403425781167 : Rat) / 274877906944), ((806851562335 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_27a8fe397470f040 : q11EdgeS002G002082P06AtanSeries.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf9d7edd8f1f7506 : q11EdgeS002G002082P06AtanSeries.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanSeries_exact : atser q11EdgeS002G002082P06AtanRatio = q11EdgeS002G002082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P06AtanRatio q11EdgeS002G002082P06AtanDown q11EdgeS002G002082P06AtanUp q11EdgeS002G002082P06AtanH0 q11EdgeS002G002082P06AtanP6 q11EdgeS002G002082P06AtanSeries
    q11EdgeS002G002082P06AtanDown_exact q11EdgeS002G002082P06AtanUp_exact q11EdgeS002G002082P06AtanH0_exact q11EdgeS002G002082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06AtanDown = N3.frac (14226195771) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G002082P06AtanUp = N3.frac (113809566169) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P06AtanH0 = N3.frac (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_03260a0f4acba003
  have hBridge7 : q11EdgeS002G002082P06AtanP6 = N3.frac (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_39cdccdf7214f2e1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (14226195771 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14226195771 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (14226195771 : Int) * (922603816347257559846429397330836170043709523100050715300083662193693428506497617402941753993963128095999821028213 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (13125142510427816165335053301758020210169657302678368295887575191046114035489627250719305983628240612449243935928320652287223 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) = N3.frac (13125142510427816165335053301758020210169657302678368295887575191046114035489627250719305983628240612449243935928320652287223) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14226195771 : Int) * (68717186585995064475669645203578424642761130727488745237450303232153355763828578980292908967593629824575211623461113890641 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) = N3.frac (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat)) = N3.frac (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13125142510427816165335053301758020210169657302678368295887575191046114035489627250719305983628240612449243935928320652287223 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) - ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat))) = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13125142510427816165335053301758020210169657302678368295887575191046114035489627250719305983628240612449243935928320652287223 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (977584149204700914070643838988217818719690583718578540947111894663927700990836605058382473896068472656911347469112542813986350679211 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3223050119855233708848632671540244622462006293823193234541127176497066808452281694954911456956170919265196008615359365372001512377506728909292619051 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) + ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat))) = N3.frac (3223050119855233708848632671540244622462006293823193234541127176497066808452281694954911456956170919265196008615359365372001512377506728909292619051) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((113809566169 : Int) * 137438953472 - (14226195771 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G002082P06AtanUp - q11EdgeS002G002082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3223050119855233708848632671540244622462006293823193234541127176497066808452281694954911456956170919265196008615359365372001512377506728909292619051 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) + ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P06AtanUp - q11EdgeS002G002082P06AtanDown)) = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P06AtanSeries.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27a8fe397470f040
  have hBridge52 : q11EdgeS002G002082P06AtanSeries.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf9d7edd8f1f7506
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) - ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat))) = q11EdgeS002G002082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanH0) + ((q11EdgeS002G002082P06AtanDown * q11EdgeS002G002082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P06AtanUp - q11EdgeS002G002082P06AtanDown)) = q11EdgeS002G002082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_687f0d67f7aaeae1 : q11EdgeS002G002082P06AtanShifted.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_84b8a7537f06c51d : q11EdgeS002G002082P06AtanShifted.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanShifted_exact : atanS q11EdgeS002G002082P06AtanReduced = q11EdgeS002G002082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P06AtanReduced q11EdgeS002G002082P06AtanRatio q11EdgeS002G002082P06AtanIndex q11EdgeS002G002082P06AtanSeries q11EdgeS002G002082P06AtanShifted
    q11EdgeS002G002082P06AtanIndex_exact q11EdgeS002G002082P06AtanRatio_exact q11EdgeS002G002082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06AtanSeries.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_27a8fe397470f040
  have hBridge5 : q11EdgeS002G002082P06AtanSeries.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cf9d7edd8f1f7506
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P06AtanSeries.lo) = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P06AtanSeries.hi) = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P06AtanShifted.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_687f0d67f7aaeae1
  have hBridge17 : q11EdgeS002G002082P06AtanShifted.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84b8a7537f06c51d
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P06AtanSeries.lo) = q11EdgeS002G002082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P06AtanSeries.hi) = q11EdgeS002G002082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d3166484d6154a2a : q11EdgeS002G002082P06AtanPositive.lo = N3.frac (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb1b74870694a589 : q11EdgeS002G002082P06AtanPositive.hi = N3.frac (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G002082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P06AtanPositive_exact : atanP q11EdgeS002G002082P06AtanMagnitude = q11EdgeS002G002082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P06AtanMagnitude q11EdgeS002G002082P06AtanReduced q11EdgeS002G002082P06AtanShifted q11EdgeS002G002082P06AtanPositive
    q11EdgeS002G002082P06AtanReduced_exact q11EdgeS002G002082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06AtanMagnitude = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (280356469061914121169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251336995951914121168 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P06AtanShifted.lo = N3.frac (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_687f0d67f7aaeae1
  have hBridge24 : q11EdgeS002G002082P06AtanShifted.hi = N3.frac (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_84b8a7537f06c51d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3223050119883654238654097612846489666668877096123505539308627386588542265068680910869032992942480186521620904284356368658246529725610952980786496811 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P06AtanShifted.hi) = N3.frac (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (3223050119854480969053745051836410226705985366102779072791663871020537532293390470625148512770275964760296035891413543634450295719539959419269626581 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P06AtanShifted.lo) = N3.frac (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P06AtanPositive.lo = N3.frac (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3166484d6154a2a
  have hBridge46 : q11EdgeS002G002082P06AtanPositive.hi = N3.frac (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eb1b74870694a589
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P06AtanShifted.hi) = q11EdgeS002G002082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P06AtanShifted.lo) = q11EdgeS002G002082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P06AtanValue_exact : atanI q11EdgeS002G002082P06AtanArgument = q11EdgeS002G002082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P06AtanArgument q11EdgeS002G002082P06AtanMagnitude q11EdgeS002G002082P06AtanPositive q11EdgeS002G002082P06AtanValue
    q11EdgeS002G002082P06AtanMagnitude_exact q11EdgeS002G002082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06AtanArgument = N3.frac (280356469061914121169) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (280356469061914121169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280356469061914121169 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P06AtanPositive.lo = N3.frac (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3166484d6154a2a
  have hBridge10 : q11EdgeS002G002082P06AtanPositive.hi = N3.frac (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_eb1b74870694a589
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1613703124668 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 298244003128043309249534324710350058377015117055535432783640416346947184891457920977349676197486756741712364761705013562916080246016911706492308599329765873156096 rfl
  have hInt13 : (874753909145603625310995470966321757361049894924862752220443219304549504232483172743566389822826467112412259197661321934406520067189844833788497563549104514640321 : Int) * 1099511627776 < ((1613703124668 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 297777706097860816653209744774925109480030388622190573153938951593001299635860153390254848255973071278571669595848092653198616953798375614902891400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P06AtanPositive.lo) = N3.frac (1613703124668) 1099511627776 := root129_rdn_cert (1613703124668 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1613703124670 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314030104067988922124929443878860951008661869836498820939891516171432333211798030431808661934239995139626705555232675541486977021650372553377987045711621990121471 rfl
  have hInt17 : (874753909146160061272844608767556858129015987442179082941720091035513908126445865883083875168669467353660317304107980987834131836078268658812797975016625775466047 : Int) * 1099511627776 ≤ (1613703124670 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 281991605157915203777814625606414216848383635841227184997687851768516151315520043935795862519219832880657328802320430674627720178164914768017212954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS002G002082P06AtanPositive.hi) = N3.frac (1613703124670) 1099511627776 := root129_rup_cert (1613703124670 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P06AtanValue.lo = N3.frac (403425781167) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G002082P06AtanValue.hi = N3.frac (806851562335) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613703124668 : Int) * 274877906944 = (403425781167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P06AtanPositive.lo) = q11EdgeS002G002082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613703124670 : Int) * 549755813888 = (806851562335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P06AtanPositive.hi) = q11EdgeS002G002082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P06 : EV := ⟨⟨((-781399817303 : Rat) / 1099511627776), ((-781399817301 : Rat) / 1099511627776)⟩, ⟨((186403777621 : Rat) / 549755813888), ((372807555243 : Rat) / 1099511627776)⟩, ⟨((403425781167 : Rat) / 274877906944), ((806851562335 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G002082P06AtU_exact : edge q11EdgeS002G002082P06U q11EdgeS002G002082Y = q11EdgeS002G002082P06 := by
  refine q11Edge082_exact q11EdgeS002G002082P06U q11EdgeS002G002082Y q11EdgeS002G002082P06LogArgument q11EdgeS002G002082P06AtanArgument q11EdgeS002G002082P06LogValue q11EdgeS002G002082P06AtanValue q11EdgeS002G002082P06
    q11EdgeS002G002082P06LogArgument_exact q11EdgeS002G002082P06AtanArgument_exact q11EdgeS002G002082P06LogValue_exact q11EdgeS002G002082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P06U = N3.frac (280356469061914121169) (200802930740815405000) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (200802930740815405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200802930740815404999 rfl
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (280356469061914121169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280356469061914121169 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P06LogValue.lo = N3.frac (186403777621) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G002082P06LogValue.hi = N3.frac (372807555243) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (186403777621 : Int) * (549755813888 : Int) = (186403777621 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) = N3.frac (186403777621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (372807555243 : Int) * (1099511627776 : Int) = (372807555243 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) = N3.frac (372807555243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P06AtanValue.lo = N3.frac (403425781167) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G002082P06AtanValue.hi = N3.frac (806851562335) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((186403777621 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-363352036267 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) - (1 : Rat)) = N3.frac (-363352036267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280356469061914121169 : Int) * (-363352036267 : Int) * (110392578620512667756543344640000 : Int) = (-101868093914272683223437920436123 : Int) * 200802930740815405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) - (1 : Rat))) = N3.frac (-101868093914272683223437920436123) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (403425781167 : Int) * (86244202047275521684799488 : Int) = (18292505638213282686515625 : Int) * 40160586148163081 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.lo) = N3.frac (18292505638213282686515625) (86244202047275521684799488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86244202047275521684799488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110392578620512667756543344640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101868093914272683223437920436123 : Int) * 86244202047275521684799488 + (18292505638213282686515625 : Int) * 110392578620512667756543344640000) * (110392578620512667756543344640000 : Int) = (-78453686697359681384697920436123 : Int) * 110392578620512667756543344640000 * 86244202047275521684799488 := rfl
  have hBridge57 : ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.lo)) = N3.frac (-78453686697359681384697920436123) (110392578620512667756543344640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((372807555243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-726704072533 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) - (1 : Rat)) = N3.frac (-726704072533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280356469061914121169 : Int) * (-726704072533 : Int) * (220785157241025335513086689280000 : Int) = (-203736187828265009977813926751077 : Int) * 200802930740815405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) - (1 : Rat))) = N3.frac (-203736187828265009977813926751077) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (806851562335 : Int) * (172488404094551043369598976 : Int) = (36585011276471908299765625 : Int) * 40160586148163081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.hi) = N3.frac (36585011276471908299765625) (172488404094551043369598976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172488404094551043369598976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220785157241025335513086689280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-203736187828265009977813926751077 : Int) * 172488404094551043369598976 + (36585011276471908299765625 : Int) * 220785157241025335513086689280000) * (220785157241025335513086689280000 : Int) = (-156907373394380967354113926751077 : Int) * 220785157241025335513086689280000 * 172488404094551043369598976 := rfl
  have hBridge77 : ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.hi)) = N3.frac (-156907373394380967354113926751077) (220785157241025335513086689280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110392578620512667756543344640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-781399817303 : Int) * 110392578620512667756543344640000 ≤ (-78453686697359681384697920436123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33401592518172227732828745367552 rfl
  have hInt80 : (-78453686697359681384697920436123 : Int) * 1099511627776 < ((-781399817303 : Int)+1) * 110392578620512667756543344640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76990986102340440023714599272447 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.lo))) = N3.frac (-781399817303) 1099511627776 := root129_rdn_cert (-781399817303 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220785157241025335513086689280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-781399817301 : Int)-1) * 220785157241025335513086689280000 < (-156907373394380967354113926751077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218087721683872021252138491445247 rfl
  have hInt84 : (-156907373394380967354113926751077 : Int) * 1099511627776 ≤ (-781399817301 : Int) * 220785157241025335513086689280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2697435557153314260948197834752 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.hi))) = N3.frac (-781399817301) 1099511627776 := root129_rup_cert (-781399817301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P06.g.lo = N3.frac (-781399817303) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-781399817303 : Int) * 1099511627776 = (-781399817303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.lo))) = q11EdgeS002G002082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P06.g.hi = N3.frac (-781399817301) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-781399817301 : Int) * 1099511627776 = (-781399817301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P06AtanValue.hi))) = q11EdgeS002G002082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P06.l.lo = N3.frac (186403777621) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (186403777621 : Int) * 549755813888 = (186403777621 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.lo) = q11EdgeS002G002082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P06.l.hi = N3.frac (372807555243) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (372807555243 : Int) * 1099511627776 = (372807555243 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P06LogValue.hi) = q11EdgeS002G002082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P06.a.lo = N3.frac (403425781167) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (403425781167 : Int) * 274877906944 = (403425781167 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G002082P06AtanValue.lo = q11EdgeS002G002082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P06.a.hi = N3.frac (806851562335) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (806851562335 : Int) * 549755813888 = (806851562335 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G002082P06AtanValue.hi = q11EdgeS002G002082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P06_exact : edge (q11EdgeS002G002082X - pinnedEdge 6) q11EdgeS002G002082Y = q11EdgeS002G002082P06 := by
  rw [q11EdgeS002G002082P06U_exact]
  exact q11EdgeS002G002082P06AtU_exact

end Li2Lean.P0.Q11Data
end
