/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082F01U : Rat := ((4897014974757449593309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082F01LogArgument : Rat := ((24048817532465978914718121304335969497569481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082F01AtanArgument : Rat := ((4897014974757449593309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082F01U_exact : q11EdgeS002G038082X + frequencyEdge 1 = q11EdgeS002G038082F01U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 2 + (3 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (4897014974757449593309 : Int) * 1260383001005667205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G038082X + frequencyEdge 1) = N3.frac (4897014974757449593309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082F01U = N3.frac (4897014974757449593309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4897014974757449593309 : Int) * 1260383001005667205000 = (4897014974757449593309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X + frequencyEdge 1) = q11EdgeS002G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082F01LogArgument_exact : q11EdgeS002G038082F01U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082F01LogArgument := by
  have hBridge1 : q11EdgeS002G038082F01U = N3.frac (4897014974757449593309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4897014974757449593309 : Int) * (4897014974757449593309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (23980755662998704677542496304335969497569481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082F01U * q11EdgeS002G038082F01U) = N3.frac (23980755662998704677542496304335969497569481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01U ^ 2) = (q11EdgeS002G038082F01U * q11EdgeS002G038082F01U) := pow_two q11EdgeS002G038082F01U
  have hBridge8 : (q11EdgeS002G038082F01U ^ 2) = N3.frac (23980755662998704677542496304335969497569481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23980755662998704677542496304335969497569481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082F01U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082F01LogArgument = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 = (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082F01U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082F01AtanArgument_exact : q11EdgeS002G038082F01U / q11EdgeS002G038082Y = q11EdgeS002G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G038082F01U = N3.frac (4897014974757449593309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4897014974757449593309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (4897014974757449593309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082F01U / q11EdgeS002G038082Y) = N3.frac (4897014974757449593309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082F01AtanArgument = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4897014974757449593309 : Int) * 260886698525000000000 = (4897014974757449593309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082F01U / q11EdgeS002G038082Y) = q11EdgeS002G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082F01LogK : Int := 4
def q11EdgeS002G038082F01LogDown : Rat := ((520161855277 : Rat) / 549755813888)
def q11EdgeS002G038082F01LogUp : Rat := ((1040323710555 : Rat) / 1099511627776)
def q11EdgeS002G038082F01LogY : Rat := ((-29593958611 : Rat) / 1069917669165)
theorem q11EdgeS002G038082F01LogK_exact : logRed q11EdgeS002G038082F01LogArgument = q11EdgeS002G038082F01LogK := by
  have hBridge1 : q11EdgeS002G038082F01LogArgument = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (311827900644934526658116857112738959868921 : Int) * 24048817532465978914718121304335969497569481 + (-4720669802241216316439525139877282719463194 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082F01LogArgument.num = (24048817532465978914718121304335969497569481 : Int) ∧ q11EdgeS002G038082F01LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (311827900644934526658116857112738959868921) (-4720669802241216316439525139877282719463194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24048817532465978914718121304335969497569481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24048817532465978914718121304335969497569481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24048817532465978914718121304335969497569481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25417044947584827179046344435400192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24048817532465978914718121304335969497569481 : Int) * 1 * (25417044947584827179046344435400192400000000 : Int) = (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082F01LogArgument / pow2z (4 : Int)) = N3.frac (24048817532465978914718121304335969497569481) (25417044947584827179046344435400192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25417044947584827179046344435400192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25417044947584827179046344435400192399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (24048817532465978914718121304335969497569481 : Int) * 3 ≤ (4 : Int) * 25417044947584827179046344435400192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29521727192941371972031013828592861107291557 rfl
  have hBridge42 : (q11EdgeS002G038082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25417044947584827179046344435400192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25417044947584827179046344435400192399999999 rfl
  have hInt45 : (2 : Int) * 25417044947584827179046344435400192400000000 ≤ (24048817532465978914718121304335969497569481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21312362702228282386061675042207523692708443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G038082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24048817532465978914718121304335969497569481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G038082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G038082F01LogDown_exact : rdn (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK) = q11EdgeS002G038082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogArgument = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25417044947584827179046344435400192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24048817532465978914718121304335969497569481 : Int) * 1 * (25417044947584827179046344435400192400000000 : Int) = (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK) = N3.frac (24048817532465978914718121304335969497569481) (25417044947584827179046344435400192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25417044947584827179046344435400192400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1040323710554 : Int) * 25417044947584827179046344435400192400000000 ≤ (24048817532465978914718121304335969497569481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20430352286693877370007799566194340369504256 rfl
  have hInt18 : (24048817532465978914718121304335969497569481 : Int) * 1099511627776 < ((1040323710554 : Int)+1) * 25417044947584827179046344435400192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4986692660890949809038544869205852030495743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK)) = N3.frac (1040323710554) 1099511627776 := root129_rdn_cert (1040323710554 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F01LogDown = N3.frac (520161855277) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040323710554 : Int) * 549755813888 = (520161855277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK)) = q11EdgeS002G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F01LogUp_exact : rup (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK) = q11EdgeS002G038082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogArgument = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25417044947584827179046344435400192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24048817532465978914718121304335969497569481 : Int) * 1 * (25417044947584827179046344435400192400000000 : Int) = (24048817532465978914718121304335969497569481 : Int) * 1588565309224051698690396527212512025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK) = N3.frac (24048817532465978914718121304335969497569481) (25417044947584827179046344435400192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25417044947584827179046344435400192400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1040323710555 : Int)-1) * 25417044947584827179046344435400192400000000 < (24048817532465978914718121304335969497569481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20430352286693877370007799566194340369504255 rfl
  have hInt18 : (24048817532465978914718121304335969497569481 : Int) * 1099511627776 ≤ (1040323710555 : Int) * 25417044947584827179046344435400192400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4986692660890949809038544869205852030495744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK)) = N3.frac (1040323710555) 1099511627776 := root129_rup_cert (1040323710555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F01LogUp = N3.frac (1040323710555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040323710555 : Int) * 1099511627776 = (1040323710555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082F01LogArgument / pow2z q11EdgeS002G038082F01LogK)) = q11EdgeS002G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F01LogY_exact : logCoordinate q11EdgeS002G038082F01LogDown = q11EdgeS002G038082F01LogY := by
  have hBridge1 : q11EdgeS002G038082F01LogDown = N3.frac (520161855277) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((520161855277 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-29593958611 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082F01LogDown - (1 : Rat)) = N3.frac (-29593958611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((520161855277 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1069917669165 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082F01LogDown + (1 : Rat)) = N3.frac (1069917669165) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-29593958611 : Int) * 549755813888 * (1069917669165 : Int) = (-29593958611 : Int) * 549755813888 * (1069917669165 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082F01LogDown - (1 : Rat)) / (q11EdgeS002G038082F01LogDown + (1 : Rat))) = N3.frac (-29593958611) (1069917669165) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082F01LogDown = ((q11EdgeS002G038082F01LogDown - (1 : Rat)) / (q11EdgeS002G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082F01LogDown = N3.frac (-29593958611) (1069917669165) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt23 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-29593958611 : Int) * 1069917669165 = (-29593958611 : Int) * 1069917669165 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082F01LogDown = q11EdgeS002G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082F01LogH0 : Rat := ((7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292 : Rat) / 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625)
def q11EdgeS002G038082F01LogH1 : Rat := ((2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027 : Rat) / 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625)
def q11EdgeS002G038082F01LogH2 : Rat := ((1100629112074752084791158267478414942595248517102746114060897370464713312 : Rat) / 5500138033794970803359281741462157099499546399707713120830215825271140625)
def q11EdgeS002G038082F01LogH3 : Rat := ((4807633863890183388167596260683531880683090246029 : Rat) / 33633410613585294930367324168501874031648287649375)
def q11EdgeS002G038082F01LogH4 : Rat := ((466660897340094686637532 : Rat) / 4197320668902043436589825)
def q11EdgeS002G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F01LogP1 : Rat := ((875802386269581049321 : Rat) / 1144723818791466391797225)
def q11EdgeS002G038082F01LogP2 : Rat := ((767029819795492448504104901965011434561041 : Rat) / 1310392621308517984300025616954618468765517700625)
def q11EdgeS002G038082F01LogP3 : Rat := ((671766546516819022125843595828921259153430187800554957806103161 : Rat) / 1500037645580446582734349565853315572590785381738467214771877043255765625)
def q11EdgeS002G038082F01LogP4 : Rat := ((588334744455505619216749043049526919248586910402220410334506172357440316200355003681 : Rat) / 1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625)
def q11EdgeS002G038082F01LogP5 : Rat := ((515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601 : Rat) / 1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625)
def q11EdgeS002G038082F01LogP6 : Rat := ((451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921 : Rat) / 2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625)
theorem q11EdgeS002G038082F01LogH6_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 6 0 = q11EdgeS002G038082F01LogH6 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082F01LogH5_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 5 1 = q11EdgeS002G038082F01LogH5 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1144723818791466391797225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH6)) = q11EdgeS002G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 5 0 q11EdgeS002G038082F01LogH6 q11EdgeS002G038082F01LogH5 q11EdgeS002G038082F01LogH6_exact hBridge32
theorem q11EdgeS002G038082F01LogH4_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 4 2 = q11EdgeS002G038082F01LogH4 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH4 = N3.frac (466660897340094686637532) (4197320668902043436589825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12591962006706130309769475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (1 : Int) * (12591962006706130309769475 : Int) = (875802386269581049321 : Int) * 1144723818791466391797225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH5) = N3.frac (875802386269581049321) (12591962006706130309769475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12591962006706130309769475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4197320668902043436589825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12591962006706130309769475 + (875802386269581049321 : Int) * 9) * (4197320668902043436589825 : Int) = (466660897340094686637532 : Int) * 9 * 12591962006706130309769475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH5)) = N3.frac (466660897340094686637532) (4197320668902043436589825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4197320668902043436589825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4197320668902043436589825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (466660897340094686637532 : Int) * 4197320668902043436589825 = (466660897340094686637532 : Int) * 4197320668902043436589825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH5)) = q11EdgeS002G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 4 1 q11EdgeS002G038082F01LogH5 q11EdgeS002G038082F01LogH4 q11EdgeS002G038082F01LogH5_exact hBridge32
theorem q11EdgeS002G038082F01LogH3_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 3 3 = q11EdgeS002G038082F01LogH3 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH3 = N3.frac (4807633863890183388167596260683531880683090246029) (33633410613585294930367324168501874031648287649375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH4 = N3.frac (466660897340094686637532) (4197320668902043436589825) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4197320668902043436589825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4804772944797899275766760595500267718806898235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (466660897340094686637532 : Int) * (4804772944797899275766760595500267718806898235625 : Int) = (408702727469158914405095026180594553741715772 : Int) * 1144723818791466391797225 * 4197320668902043436589825 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH4) = N3.frac (408702727469158914405095026180594553741715772) (4804772944797899275766760595500267718806898235625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4804772944797899275766760595500267718806898235625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33633410613585294930367324168501874031648287649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4804772944797899275766760595500267718806898235625 + (408702727469158914405095026180594553741715772 : Int) * 7) * (33633410613585294930367324168501874031648287649375 : Int) = (4807633863890183388167596260683531880683090246029 : Int) * 7 * 4804772944797899275766760595500267718806898235625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH4)) = N3.frac (4807633863890183388167596260683531880683090246029) (33633410613585294930367324168501874031648287649375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33633410613585294930367324168501874031648287649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33633410613585294930367324168501874031648287649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4807633863890183388167596260683531880683090246029 : Int) * 33633410613585294930367324168501874031648287649375 = (4807633863890183388167596260683531880683090246029 : Int) * 33633410613585294930367324168501874031648287649375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH4)) = q11EdgeS002G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 3 2 q11EdgeS002G038082F01LogH4 q11EdgeS002G038082F01LogH3 q11EdgeS002G038082F01LogH4_exact hBridge32
theorem q11EdgeS002G038082F01LogH2_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 2 4 = q11EdgeS002G038082F01LogH2 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH2 = N3.frac (1100629112074752084791158267478414942595248517102746114060897370464713312) (5500138033794970803359281741462157099499546399707713120830215825271140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH3 = N3.frac (4807633863890183388167596260683531880683090246029) (33633410613585294930367324168501874031648287649375) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33633410613585294930367324168501874031648287649375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (4807633863890183388167596260683531880683090246029 : Int) * (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) = (601505315757924119301919185983522695339237161203489894854205410485187 : Int) * 1144723818791466391797225 * 33633410613585294930367324168501874031648287649375 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH3) = N3.frac (601505315757924119301919185983522695339237161203489894854205410485187) (5500138033794970803359281741462157099499546399707713120830215825271140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5500138033794970803359281741462157099499546399707713120830215825271140625 + (601505315757924119301919185983522695339237161203489894854205410485187 : Int) * 5) * (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) = (1100629112074752084791158267478414942595248517102746114060897370464713312 : Int) * 5 * 5500138033794970803359281741462157099499546399707713120830215825271140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH3)) = N3.frac (1100629112074752084791158267478414942595248517102746114060897370464713312) (5500138033794970803359281741462157099499546399707713120830215825271140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1100629112074752084791158267478414942595248517102746114060897370464713312 : Int) * 5500138033794970803359281741462157099499546399707713120830215825271140625 = (1100629112074752084791158267478414942595248517102746114060897370464713312 : Int) * 5500138033794970803359281741462157099499546399707713120830215825271140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH3)) = q11EdgeS002G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 2 3 q11EdgeS002G038082F01LogH3 q11EdgeS002G038082F01LogH2 q11EdgeS002G038082F01LogH3_exact hBridge32
theorem q11EdgeS002G038082F01LogH1_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 1 5 = q11EdgeS002G038082F01LogH1 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH1 = N3.frac (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027) (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH2 = N3.frac (1100629112074752084791158267478414942595248517102746114060897370464713312) (5500138033794970803359281741462157099499546399707713120830215825271140625) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5500138033794970803359281741462157099499546399707713120830215825271140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (1100629112074752084791158267478414942595248517102746114060897370464713312 : Int) * (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) = (963933602752838037164922900770154821112787172484219928076089578553313713080329520052397261152 : Int) * 1144723818791466391797225 * 5500138033794970803359281741462157099499546399707713120830215825271140625 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH2) = N3.frac (963933602752838037164922900770154821112787172484219928076089578553313713080329520052397261152) (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 + (963933602752838037164922900770154821112787172484219928076089578553313713080329520052397261152 : Int) * 3) * (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) = (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027 : Int) * 3 * 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH2)) = N3.frac (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027) (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027 : Int) * 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 = (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027 : Int) * 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH2)) = q11EdgeS002G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 1 4 q11EdgeS002G038082F01LogH2 q11EdgeS002G038082F01LogH1 q11EdgeS002G038082F01LogH2_exact hBridge32
theorem q11EdgeS002G038082F01LogH0_exact : hsum (q11EdgeS002G038082F01LogY ^ 2) 0 6 = q11EdgeS002G038082F01LogH0 := by
  have hBridge1 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt2 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge6 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge8 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F01LogH0 = N3.frac (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292) (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F01LogH1 = N3.frac (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027) (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625) := rfl
  have hInt19 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (875802386269581049321 : Int) * (2099676938244741641775282703067965612297872311470707398757307098372626786112150772261392217183027 : Int) * (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) = (1838902072909952494067471834871778803790910948853385388681448037000636475360067810401495354665111859306965145371074667 : Int) * 1144723818791466391797225 * 6296139013925966411214353340501586372430278572894669536487693026382220417197211328224019459765625 := rfl
  have hBridge23 : ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH1) = N3.frac (1838902072909952494067471834871778803790910948853385388681448037000636475360067810401495354665111859306965145371074667) (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 + (1838902072909952494067471834871778803790910948853385388681448037000636475360067810401495354665111859306965145371074667 : Int) * 1) * (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) = (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292 : Int) * 1 * 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH1)) = N3.frac (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292) (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292 : Int) * 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 = (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292 : Int) * 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F01LogY ^ 2) * q11EdgeS002G038082F01LogH1)) = q11EdgeS002G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 0 5 q11EdgeS002G038082F01LogH1 q11EdgeS002G038082F01LogH0 q11EdgeS002G038082F01LogH1_exact hBridge32
theorem q11EdgeS002G038082F01LogP0_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F01LogP0 := by
  have hBridge1 : q11EdgeS002G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082F01LogP1_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F01LogP1 := by
  have hBridge1 : q11EdgeS002G038082F01LogP1 = N3.frac (875802386269581049321) (1144723818791466391797225) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (875802386269581049321 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP0 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (875802386269581049321 : Int) * 1144723818791466391797225 = (875802386269581049321 : Int) * 1144723818791466391797225 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP0 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 0 q11EdgeS002G038082F01LogP0 q11EdgeS002G038082F01LogP1 q11EdgeS002G038082F01LogP0_exact hBridge19
theorem q11EdgeS002G038082F01LogP2_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F01LogP2 := by
  have hBridge1 : q11EdgeS002G038082F01LogP2 = N3.frac (767029819795492448504104901965011434561041) (1310392621308517984300025616954618468765517700625) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP1 = N3.frac (875802386269581049321) (1144723818791466391797225) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1310392621308517984300025616954618468765517700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875802386269581049321 : Int) * (875802386269581049321 : Int) * (1310392621308517984300025616954618468765517700625 : Int) = (767029819795492448504104901965011434561041 : Int) * 1144723818791466391797225 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP1 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (767029819795492448504104901965011434561041) (1310392621308517984300025616954618468765517700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1310392621308517984300025616954618468765517700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1310392621308517984300025616954618468765517700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (767029819795492448504104901965011434561041 : Int) * 1310392621308517984300025616954618468765517700625 = (767029819795492448504104901965011434561041 : Int) * 1310392621308517984300025616954618468765517700625 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP1 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 1 q11EdgeS002G038082F01LogP1 q11EdgeS002G038082F01LogP2 q11EdgeS002G038082F01LogP1_exact hBridge19
theorem q11EdgeS002G038082F01LogP3_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F01LogP3 := by
  have hBridge1 : q11EdgeS002G038082F01LogP3 = N3.frac (671766546516819022125843595828921259153430187800554957806103161) (1500037645580446582734349565853315572590785381738467214771877043255765625) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP2 = N3.frac (767029819795492448504104901965011434561041) (1310392621308517984300025616954618468765517700625) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1310392621308517984300025616954618468765517700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1500037645580446582734349565853315572590785381738467214771877043255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (767029819795492448504104901965011434561041 : Int) * (875802386269581049321 : Int) * (1500037645580446582734349565853315572590785381738467214771877043255765625 : Int) = (671766546516819022125843595828921259153430187800554957806103161 : Int) * 1310392621308517984300025616954618468765517700625 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP2 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (671766546516819022125843595828921259153430187800554957806103161) (1500037645580446582734349565853315572590785381738467214771877043255765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1500037645580446582734349565853315572590785381738467214771877043255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1500037645580446582734349565853315572590785381738467214771877043255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (671766546516819022125843595828921259153430187800554957806103161 : Int) * 1500037645580446582734349565853315572590785381738467214771877043255765625 = (671766546516819022125843595828921259153430187800554957806103161 : Int) * 1500037645580446582734349565853315572590785381738467214771877043255765625 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP2 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 2 q11EdgeS002G038082F01LogP2 q11EdgeS002G038082F01LogP3 q11EdgeS002G038082F01LogP2_exact hBridge19
theorem q11EdgeS002G038082F01LogP4_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F01LogP4 := by
  have hBridge1 : q11EdgeS002G038082F01LogP4 = N3.frac (588334744455505619216749043049526919248586910402220410334506172357440316200355003681) (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP3 = N3.frac (671766546516819022125843595828921259153430187800554957806103161) (1500037645580446582734349565853315572590785381738467214771877043255765625) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1500037645580446582734349565853315572590785381738467214771877043255765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (671766546516819022125843595828921259153430187800554957806103161 : Int) * (875802386269581049321 : Int) * (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 : Int) = (588334744455505619216749043049526919248586910402220410334506172357440316200355003681 : Int) * 1500037645580446582734349565853315572590785381738467214771877043255765625 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP3 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (588334744455505619216749043049526919248586910402220410334506172357440316200355003681) (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (588334744455505619216749043049526919248586910402220410334506172357440316200355003681 : Int) * 1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 = (588334744455505619216749043049526919248586910402220410334506172357440316200355003681 : Int) * 1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP3 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 3 q11EdgeS002G038082F01LogP3 q11EdgeS002G038082F01LogP4 q11EdgeS002G038082F01LogP3_exact hBridge19
theorem q11EdgeS002G038082F01LogP5_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F01LogP5 := by
  have hBridge1 : q11EdgeS002G038082F01LogP5 = N3.frac (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601) (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP4 = N3.frac (588334744455505619216749043049526919248586910402220410334506172357440316200355003681) (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (588334744455505619216749043049526919248586910402220410334506172357440316200355003681 : Int) * (875802386269581049321 : Int) * (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 : Int) = (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601 : Int) * 1717128821979809021240278183773159919753712338062182600860279916286060113781057634970187125390625 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP4 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601) (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601 : Int) * 1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 = (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601 : Int) * 1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP4 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 4 q11EdgeS002G038082F01LogP4 q11EdgeS002G038082F01LogP5 q11EdgeS002G038082F01LogP4_exact hBridge19
theorem q11EdgeS002G038082F01LogP6_exact : (q11EdgeS002G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F01LogP6 := by
  have hBridge1 : q11EdgeS002G038082F01LogP6 = N3.frac (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921) (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625) := rfl
  have hBridge2 : q11EdgeS002G038082F01LogP5 = N3.frac (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601) (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625) := rfl
  have hBridge3 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hInt4 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge8 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge10 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge9.trans hBridge8
  have hInt11 : (1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (515264973119435989908753854690055461212755811922303347221555552268672840339335410993780320431036797550601 : Int) * (875802386269581049321 : Int) * (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 : Int) = (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921 : Int) * 1965638262453619054688393283924055834170301626712126118353850625717201878188513490105620247073554061172939865023916015625 * 1144723818791466391797225 := rfl
  have hBridge15 : (q11EdgeS002G038082F01LogP5 * (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921) (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921 : Int) * 2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 = (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921 : Int) * 2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 := rfl
  have hBridge19 : (q11EdgeS002G038082F01LogP5 * (q11EdgeS002G038082F01LogY ^ 2)) = q11EdgeS002G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01LogY ^ 2) 5 q11EdgeS002G038082F01LogP5 q11EdgeS002G038082F01LogP6 q11EdgeS002G038082F01LogP5_exact hBridge19
def q11EdgeS002G038082F01LogPositive : QI := ⟨((2987652963061 : Rat) / 1099511627776), ((2987652963063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082F01LogPositive_exact : logPos q11EdgeS002G038082F01LogArgument q11EdgeS002G038082F01LogK = q11EdgeS002G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082F01LogArgument q11EdgeS002G038082F01LogK q11EdgeS002G038082F01LogDown q11EdgeS002G038082F01LogUp q11EdgeS002G038082F01LogY q11EdgeS002G038082F01LogH0 q11EdgeS002G038082F01LogP6 q11EdgeS002G038082F01LogPositive
    q11EdgeS002G038082F01LogDown_exact q11EdgeS002G038082F01LogUp_exact q11EdgeS002G038082F01LogY_exact q11EdgeS002G038082F01LogH0_exact q11EdgeS002G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01LogDown = N3.frac (520161855277) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G038082F01LogUp = N3.frac (1040323710555) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G038082F01LogY = N3.frac (-29593958611) (1069917669165) := rfl
  have hBridge7 : q11EdgeS002G038082F01LogH0 = N3.frac (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292) (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625) := rfl
  have hBridge8 : q11EdgeS002G038082F01LogP6 = N3.frac (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921) (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (520161855277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 520161855276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1069917669165 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1069917669164 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-29593958611 : Int) * 1 < (0 : Int) * 1069917669165 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29593958610 rfl
  have hBridge16 : q11EdgeS002G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082F01LogY) = N3.frac (29593958611) (1069917669165) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-29593958611) (1069917669165))
  have hInt18 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-29593958611 : Int) * (7209179197736179819684842846223076504094896875559982486019467075666740856499909531531009067957696669493419803566396465292 : Int) * (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) = (-213348150797086690481006682255165163735270950151635339139144994777558734136521013001373081820205761535880812003591687184268146029412 : Int) * 1069917669165 * 7207340295663269867190775374388204725291105964611129100630785627629740220024549463720607572603031557634112838421025390625 := rfl
  have hBridge22 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0) = N3.frac (-213348150797086690481006682255165163735270950151635339139144994777558734136521013001373081820205761535880812003591687184268146029412) (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-213348150797086690481006682255165163735270950151635339139144994777558734136521013001373081820205761535880812003591687184268146029412 : Int) * (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) = (-426696301594173380962013364510330327470541900303270678278289989555117468273042026002746163640411523071761624007183374368536292058824 : Int) * 1 * 7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) = N3.frac (-426696301594173380962013364510330327470541900303270678278289989555117468273042026002746163640411523071761624007183374368536292058824) (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2407435590152583643544524909676853126266186531453047946597474193019617669663466362008940197281857939352201780295235150805530169091977026300494759659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29593958611 : Int) * (451270293019133575068252961043542094593310702174341845120580681775708942273069489017374973600822673934973826433640460174191921 : Int) * (2407435590152583643544524909676853126266186531453047946597474193019617669663466362008940197281857939352201780295235150805530169091977026300494759659423828125 : Int) = (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 1069917669165 * 2250112938158529475363181002146743929426567665271134317371234132458620082670860208373891489495689264652580526387735880966700577717509804931640625 := rfl
  have hBridge32 : ((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) = N3.frac (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731) (2407435590152583643544524909676853126266186531453047946597474193019617669663466362008940197281857939352201780295235150805530169091977026300494759659423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1069917669165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-29593958611 : Int) * (-29593958611 : Int) * (1144723818791466391797225 : Int) = (875802386269581049321 : Int) * 1069917669165 * 1069917669165 := rfl
  have hBridge37 : (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) = N3.frac (875802386269581049321) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082F01LogY ^ 2) = (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogY) := pow_two q11EdgeS002G038082F01LogY
  have hBridge39 : (q11EdgeS002G038082F01LogY ^ 2) = N3.frac (875802386269581049321) (1144723818791466391797225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1144723818791466391797225 - (875802386269581049321 : Int) * 1) * (1144723818791466391797225 : Int) = (1143848016405196810747904 : Int) * 1 * 1144723818791466391797225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2)) = N3.frac (1143848016405196810747904) (1144723818791466391797225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2407435590152583643544524909676853126266186531453047946597474193019617669663466362008940197281857939352201780295235150805530169091977026300494759659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1144723818791466391797225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2405593715457539805509682900146589193560579043949513715109783656165092808770265223105899782411536839420976349192941132660266702350368792328640921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1143848016405196810747904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 1144723818791466391797225 * (2405593715457539805509682900146589193560579043949513715109783656165092808770265223105899782411536839420976349192941132660266702350368792328640921600000000000 : Int) = (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 2407435590152583643544524909676853126266186531453047946597474193019617669663466362008940197281857939352201780295235150805530169091977026300494759659423828125 * (1143848016405196810747904 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))) = N3.frac (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731) (2405593715457539805509682900146589193560579043949513715109783656165092808770265223105899782411536839420976349192941132660266702350368792328640921600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2405593715457539805509682900146589193560579043949513715109783656165092808770265223105899782411536839420976349192941132660266702350368792328640921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * (1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 : Int) = (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 1 * 2405593715457539805509682900146589193560579043949513715109783656165092808770265223105899782411536839420976349192941132660266702350368792328640921600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2)))) = N3.frac (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731) (1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G038082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G038082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1040323710555 : Int) * 549755813888 - (520161855277 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1040323710554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (520161855277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1040323710554 : Int) = (1 : Int) * 1099511627776 * (520161855277 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) / q11EdgeS002G038082F01LogDown) = N3.frac (1) (1040323710554) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-426696301594173380962013364510330327470541900303270678278289989555117468273042026002746163640411523071761624007183374368536292058824 : Int) * 1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 - (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125) * (2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000 : Int) = (-146422715455778651890569522921011784165763653748687417416811838725123381031692995820345790156754098254864659538779587485328845589495257344702140271198891277 : Int) * 7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 * 1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) = N3.frac (-146422715455778651890569522921011784165763653748687417416811838725123381031692995820345790156754098254864659538779587485328845589495257344702140271198891277) (2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-146422715455778651890569522921011784165763653748687417416811838725123381031692995820345790156754098254864659538779587485328845589495257344702140271198891277 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000) * (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Int) = (351087475141090641526099679888192316584061902949533870979146506639638968024614432559210528191290082359532373107840995469740827050504075654480333163433413370466805191 : Int) * 2646153087003293786060651190161248112916636948344465086620762021781602089647291745416489760652690523363073984112235245926293372585405671561505013760000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogK : Rat) * L2.lo)) = N3.frac (351087475141090641526099679888192316584061902949533870979146506639638968024614432559210528191290082359532373107840995469740827050504075654480333163433413370466805191) (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-426696301594173380962013364510330327470541900303270678278289989555117468273042026002746163640411523071761624007183374368536292058824 : Int) * 1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 + (13354874373982081251650339629200780116230683797610820270663837000756492422811806717907114028609963847981963924845453516450029560444581731 : Int) * 7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125) * (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) = (-732113577278893259159040378377453133292510796901019924526984150078178859203860565085086117481910743480366789064478732771041021600876309361610051026213658303 : Int) * 7711260730015027654007133494954508237552299219761768222965792889956393279843120221303203182857084035956829369976025744866783642578125 * 1202796857728769902754841450073294596780289521974756857554891828082546404385132611552949891205768419710488174596470566330133351175184396164320460800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) = N3.frac (-732113577278893259159040378377453133292510796901019924526984150078178859203860565085086117481910743480366789064478732771041021600876309361610051026213658303) (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1040323710554 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-732113577278893259159040378377453133292510796901019924526984150078178859203860565085086117481910743480366789064478732771041021600876309361610051026213658303 : Int) * 1040323710554 + (1 : Int) * 13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000) * (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) = (-732113577266175327902844424702254576475281052048008830419406635289531134433656903259918612575250824054927704094357157009671684687625669122923023826213658303 : Int) * 13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 * 1040323710554 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) / q11EdgeS002G038082F01LogDown)) = N3.frac (-732113577266175327902844424702254576475281052048008830419406635289531134433656903259918612575250824054927704094357157009671684687625669122923023826213658303) (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-732113577266175327902844424702254576475281052048008830419406635289531134433656903259918612575250824054927704094357157009671684687625669122923023826213658303 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000) * (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Int) = (351087475141214840076909506564392221076979385766903531320191284933613333966579504007232426433491893903748441357963989521344674930797975288456051376143266021963192889 : Int) * 13230765435016468930303255950806240564583184741722325433103810108908010448236458727082448803263452616815369920561176229631466862927028357807525068800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) / q11EdgeS002G038082F01LogDown)) + ((q11EdgeS002G038082F01LogK : Rat) * L2.hi)) = N3.frac (351087475141214840076909506564392221076979385766903531320191284933613333966579504007232426433491893903748441357963989521344674930797975288456051376143266021963192889) (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2987652963061 : Int) * 129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 ≤ (351087475141090641526099679888192316584061902949533870979146506639638968024614432559210528191290082359532373107840995469740827050504075654480333163433413370466805191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44806870568368662902911788434029216956239514751976744973838589892103826226640428102723907823466481327741715010266383341781873367177713482050943949839500530696585216 rfl
  have hInt115 : (351087475141090641526099679888192316584061902949533870979146506639638968024614432559210528191290082359532373107840995469740827050504075654480333163433413370466805191 : Int) * 1099511627776 < ((2987652963061 : Int)+1) * 129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84399823132964041494580945460562976057268148741405339333815805702700963306918739153940631270903173133345881870213853275712920216094047824663168050160499469303414783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogK : Rat) * L2.lo))) = N3.frac (2987652963061) 1099511627776 := root129_rdn_cert (2987652963061 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2987652963063 : Int)-1) * 129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 < (351087475141214840076909506564392221076979385766903531320191284933613333966579504007232426433491893903748441357963989521344674930797975288456051376143266021963192889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52157927635368730270403721522874419717357619556970147178971543564810292643779972422806278006094226414099220015498273091319859619318478690636332789742380542658084863 rfl
  have hInt119 : (351087475141214840076909506564392221076979385766903531320191284933613333966579504007232426433491893903748441357963989521344674930797975288456051376143266021963192889 : Int) * 1099511627776 ≤ (2987652963063 : Int) * 129206693701332704397492733894592193013507663493382084307654395594804789533559167256664539094369654461087596880480236617494793583271761306714112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77048766065963974127089012371717773296150043936411937128682852029994496889779194833858261088275428046988376864981963526174933963953282616077779210257619457341915136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) / q11EdgeS002G038082F01LogDown)) + ((q11EdgeS002G038082F01LogK : Rat) * L2.hi))) = N3.frac (2987652963063) 1099511627776 := root129_rup_cert (2987652963063 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082F01LogPositive.lo = N3.frac (2987652963061) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G038082F01LogPositive.hi = N3.frac (2987652963063) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2987652963061 : Int) * 1099511627776 = (2987652963061 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogK : Rat) * L2.lo))) = q11EdgeS002G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2987652963063 : Int) * 1099511627776 = (2987652963063 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082F01LogY * q11EdgeS002G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F01LogY) * q11EdgeS002G038082F01LogP6) / ((1 : Rat) - (q11EdgeS002G038082F01LogY ^ 2))))) + ((q11EdgeS002G038082F01LogUp - q11EdgeS002G038082F01LogDown) / q11EdgeS002G038082F01LogDown)) + ((q11EdgeS002G038082F01LogK : Rat) * L2.hi))) = q11EdgeS002G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082F01LogValue : QI := ⟨((2987652963061 : Rat) / 1099511627776), ((2987652963063 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G038082F01LogValue_exact : logI q11EdgeS002G038082F01LogArgument = q11EdgeS002G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082F01LogArgument q11EdgeS002G038082F01LogK q11EdgeS002G038082F01LogPositive q11EdgeS002G038082F01LogValue q11EdgeS002G038082F01LogK_exact q11EdgeS002G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01LogArgument = N3.frac (24048817532465978914718121304335969497569481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (24048817532465978914718121304335969497569481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24048817532465978914718121304335969497569480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F01LogPositive.lo = N3.frac (2987652963061) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G038082F01LogPositive.hi = N3.frac (2987652963063) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G038082F01LogValue.lo = N3.frac (2987652963061) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G038082F01LogValue.hi = N3.frac (2987652963063) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2987652963061 : Int) * 1099511627776 = (2987652963061 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G038082F01LogPositive.lo = q11EdgeS002G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2987652963063 : Int) * 1099511627776 = (2987652963063 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G038082F01LogPositive.hi = q11EdgeS002G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082F01AtanMagnitude : Rat := ((4897014974757449593309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082F01AtanReduced : Rat := ((260886698525000000000 : Rat) / 4897014974757449593309)
def q11EdgeS002G038082F01AtanRatio : Rat := ((260886698525000000000 : Rat) / 4897014974757449593309)
def q11EdgeS002G038082F01AtanDown : Rat := ((58576083601 : Rat) / 1099511627776)
def q11EdgeS002G038082F01AtanUp : Rat := ((29288041801 : Rat) / 549755813888)
def q11EdgeS002G038082F01AtanIndex : Nat := 0
theorem q11EdgeS002G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082F01AtanArgument = q11EdgeS002G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082F01AtanArgument = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (4897014974757449593309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897014974757449593309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082F01AtanMagnitude = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4897014974757449593309 : Int) * 260886698525000000000 = (4897014974757449593309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082F01AtanArgument = q11EdgeS002G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082F01AtanMagnitude = q11EdgeS002G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G038082F01AtanMagnitude = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (4897014974757449593309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4636128276232449593308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (4897014974757449593309 : Int) = (260886698525000000000 : Int) * 1 * (4897014974757449593309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082F01AtanMagnitude) = N3.frac (260886698525000000000) (4897014974757449593309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082F01AtanReduced = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hInt14 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 4897014974757449593309 = (260886698525000000000 : Int) * 4897014974757449593309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082F01AtanMagnitude) = q11EdgeS002G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082F01AtanIndex_exact : atIdx q11EdgeS002G038082F01AtanReduced = q11EdgeS002G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G038082F01AtanReduced = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4897014974757449593309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4897014974757449593308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 4897014974757449593309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2809921386557449593308 rfl
  have hBridge13 : q11EdgeS002G038082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082F01AtanIndex]
theorem q11EdgeS002G038082F01AtanRatio_exact : (q11EdgeS002G038082F01AtanReduced - (q11EdgeS002G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082F01AtanReduced * ((q11EdgeS002G038082F01AtanIndex : Rat) / 4)) = q11EdgeS002G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G038082F01AtanReduced = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 4897014974757449593309) * (4897014974757449593309 : Int) = (260886698525000000000 : Int) * 4897014974757449593309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082F01AtanReduced - ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (4897014974757449593309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4897014974757449593309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082F01AtanReduced * ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082F01AtanReduced * ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (4897014974757449593309 : Int) = (260886698525000000000 : Int) * 4897014974757449593309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F01AtanReduced - ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F01AtanReduced * ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (4897014974757449593309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082F01AtanRatio = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hInt35 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4897014974757449593309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 4897014974757449593309 = (260886698525000000000 : Int) * 4897014974757449593309 := rfl
  have hBridge38 : ((q11EdgeS002G038082F01AtanReduced - ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F01AtanReduced * ((q11EdgeS002G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082F01AtanDown_exact : rdn q11EdgeS002G038082F01AtanRatio = q11EdgeS002G038082F01AtanDown := by
  have hBridge1 : q11EdgeS002G038082F01AtanRatio = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hInt2 : 0 < (4897014974757449593309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58576083601 : Int) * 4897014974757449593309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3588056155188565774291 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((58576083601 : Int)+1) * 4897014974757449593309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1308958819568883819017 rfl
  have hBridge5 : (rdn q11EdgeS002G038082F01AtanRatio) = N3.frac (58576083601) 1099511627776 := root129_rdn_cert (58576083601 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58576083601 : Int) * 1099511627776 = (58576083601 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082F01AtanRatio) = q11EdgeS002G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082F01AtanUp_exact : rup q11EdgeS002G038082F01AtanRatio = q11EdgeS002G038082F01AtanUp := by
  have hBridge1 : q11EdgeS002G038082F01AtanRatio = N3.frac (260886698525000000000) (4897014974757449593309) := rfl
  have hInt2 : 0 < (4897014974757449593309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58576083602 : Int)-1) * 4897014974757449593309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3588056155188565774290 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (58576083602 : Int) * 4897014974757449593309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1308958819568883819018 rfl
  have hBridge5 : (rup q11EdgeS002G038082F01AtanRatio) = N3.frac (58576083602) 1099511627776 := root129_rup_cert (58576083602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F01AtanUp = N3.frac (29288041801) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58576083602 : Int) * 549755813888 = (29288041801 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082F01AtanRatio) = q11EdgeS002G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082F01AtanH0 : Rat := ((1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G038082F01AtanH1 : Rat := ((351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G038082F01AtanH2 : Rat := ((174564033526531967036041613306289594841114533340439997374091598274503469299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G038082F01AtanH3 : Rat := ((144370006631548988012499345458538923925016979111935 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082F01AtanH4 : Rat := ((13267303597630638851623127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F01AtanP1 : Rat := ((3431157570031341127201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082F01AtanP2 : Rat := ((11772842270383377591697070389394229262094401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082F01AtanP3 : Rat := ((40394476876810886973033167285530248371483773186404226989410901601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082F01AtanP4 : Rat := ((138599815123325640733951121008666929516484435901637680551258052830675473917133035548801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082F01AtanP5 : Rat := ((475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082F01AtanP6 : Rat := ((1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082F01AtanH6_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 6 0 = q11EdgeS002G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082F01AtanH5_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 5 1 = q11EdgeS002G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3431157570031341127201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH6)) = q11EdgeS002G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 5 0 q11EdgeS002G038082F01AtanH6 q11EdgeS002G038082F01AtanH5 q11EdgeS002G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6170173f0834b66 : q11EdgeS002G038082F01AtanH4 = N3.frac (13267303597630638851623127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanH4_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 4 2 = q11EdgeS002G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH4 = N3.frac (13267303597630638851623127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6170173f0834b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3431157570031341127201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3431157570031341127201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH5) = N3.frac (-3431157570031341127201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3431157570031341127201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267303597630638851623127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH5)) = N3.frac (13267303597630638851623127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267303597630638851623127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267303597630638851623127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH5)) = q11EdgeS002G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 4 1 q11EdgeS002G038082F01AtanH5 q11EdgeS002G038082F01AtanH4 q11EdgeS002G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_12e93226b4d7284c : q11EdgeS002G038082F01AtanH3 = N3.frac (144370006631548988012499345458538923925016979111935) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanH3_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 3 3 = q11EdgeS002G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH3 = N3.frac (144370006631548988012499345458538923925016979111935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12e93226b4d7284c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH4 = N3.frac (13267303597630638851623127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6170173f0834b66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3431157570031341127201 : Int) * (13267303597630638851623127 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45522209172914412809350425767585002988620377527 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH4) = N3.frac (-45522209172914412809350425767585002988620377527) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45522209172914412809350425767585002988620377527 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144370006631548988012499345458538923925016979111935 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH4)) = N3.frac (144370006631548988012499345458538923925016979111935) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144370006631548988012499345458538923925016979111935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144370006631548988012499345458538923925016979111935 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH4)) = q11EdgeS002G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 3 2 q11EdgeS002G038082F01AtanH4 q11EdgeS002G038082F01AtanH3 q11EdgeS002G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2de2afe4c5e166a : q11EdgeS002G038082F01AtanH2 = N3.frac (174564033526531967036041613306289594841114533340439997374091598274503469299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanH2_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 2 4 = q11EdgeS002G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH2 = N3.frac (174564033526531967036041613306289594841114533340439997374091598274503469299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2de2afe4c5e166a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH3 = N3.frac (144370006631548988012499345458538923925016979111935) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_12e93226b4d7284c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3431157570031341127201 : Int) * (144370006631548988012499345458538923925016979111935 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-70765177305616318540967853451867645161274490049255895989483130693177705 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH3) = N3.frac (-70765177305616318540967853451867645161274490049255895989483130693177705) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-70765177305616318540967853451867645161274490049255895989483130693177705 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174564033526531967036041613306289594841114533340439997374091598274503469299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH3)) = N3.frac (174564033526531967036041613306289594841114533340439997374091598274503469299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174564033526531967036041613306289594841114533340439997374091598274503469299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174564033526531967036041613306289594841114533340439997374091598274503469299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH3)) = q11EdgeS002G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 2 3 q11EdgeS002G038082F01AtanH3 q11EdgeS002G038082F01AtanH2 q11EdgeS002G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73a839aa35df27de : q11EdgeS002G038082F01AtanH1 = N3.frac (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanH1_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 1 5 = q11EdgeS002G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH1 = N3.frac (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73a839aa35df27de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH2 = N3.frac (174564033526531967036041613306289594841114533340439997374091598274503469299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b2de2afe4c5e166a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3431157570031341127201 : Int) * (174564033526531967036041613306289594841114533340439997374091598274503469299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-598956705089764988122179311318157591105484754673326208094926994687971027439873048776415757302099 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH2) = N3.frac (-598956705089764988122179311318157591105484754673326208094926994687971027439873048776415757302099) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-598956705089764988122179311318157591105484754673326208094926994687971027439873048776415757302099 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH2)) = N3.frac (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH2)) = q11EdgeS002G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 1 4 q11EdgeS002G038082F01AtanH2 q11EdgeS002G038082F01AtanH1 q11EdgeS002G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d48ce51c97d19e9 : q11EdgeS002G038082F01AtanH0 = N3.frac (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanH0_exact : hsum (-q11EdgeS002G038082F01AtanDown ^ 2) 0 6 = q11EdgeS002G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge8 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (-3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F01AtanH0 = N3.frac (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d48ce51c97d19e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F01AtanH1 = N3.frac (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73a839aa35df27de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3431157570031341127201 : Int) * (351838904221860398607056402206657941318340761434174380833166938295978283726365817705012328587232941 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1207214719652368294015296812525947417672780967062386394934155301866076490136129857584794777545562880151039046228498328141 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH1) = N3.frac (-1207214719652368294015296812525947417672780967062386394934155301866076490136129857584794777545562880151039046228498328141) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1207214719652368294015296812525947417672780967062386394934155301866076490136129857584794777545562880151039046228498328141 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH1)) = N3.frac (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F01AtanDown ^ 2)) * q11EdgeS002G038082F01AtanH1)) = q11EdgeS002G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F01AtanDown ^ 2) 0 5 q11EdgeS002G038082F01AtanH1 q11EdgeS002G038082F01AtanH0 q11EdgeS002G038082F01AtanH1_exact hBridge33
theorem q11EdgeS002G038082F01AtanP0_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9cac9a4ad284374f : q11EdgeS002G038082F01AtanP1 = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP1_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP1 = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cac9a4ad284374f
  have hBridge2 : q11EdgeS002G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP0 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3431157570031341127201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3431157570031341127201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP0 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 0 q11EdgeS002G038082F01AtanP0 q11EdgeS002G038082F01AtanP1 q11EdgeS002G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd7e4ba5a3119815 : q11EdgeS002G038082F01AtanP2 = N3.frac (11772842270383377591697070389394229262094401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP2_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP2 = N3.frac (11772842270383377591697070389394229262094401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd7e4ba5a3119815
  have hBridge2 : q11EdgeS002G038082F01AtanP1 = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cac9a4ad284374f
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3431157570031341127201 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11772842270383377591697070389394229262094401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP1 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (11772842270383377591697070389394229262094401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11772842270383377591697070389394229262094401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11772842270383377591697070389394229262094401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP1 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 1 q11EdgeS002G038082F01AtanP1 q11EdgeS002G038082F01AtanP2 q11EdgeS002G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f80c8bad7a960588 : q11EdgeS002G038082F01AtanP3 = N3.frac (40394476876810886973033167285530248371483773186404226989410901601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP3_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP3 = N3.frac (40394476876810886973033167285530248371483773186404226989410901601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f80c8bad7a960588
  have hBridge2 : q11EdgeS002G038082F01AtanP2 = N3.frac (11772842270383377591697070389394229262094401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd7e4ba5a3119815
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11772842270383377591697070389394229262094401 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (40394476876810886973033167285530248371483773186404226989410901601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP2 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (40394476876810886973033167285530248371483773186404226989410901601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40394476876810886973033167285530248371483773186404226989410901601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (40394476876810886973033167285530248371483773186404226989410901601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP2 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 2 q11EdgeS002G038082F01AtanP2 q11EdgeS002G038082F01AtanP3 q11EdgeS002G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ffa31f4172628f7 : q11EdgeS002G038082F01AtanP4 = N3.frac (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP4_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP4 = N3.frac (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ffa31f4172628f7
  have hBridge2 : q11EdgeS002G038082F01AtanP3 = N3.frac (40394476876810886973033167285530248371483773186404226989410901601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f80c8bad7a960588
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40394476876810886973033167285530248371483773186404226989410901601 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP3 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP3 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 3 q11EdgeS002G038082F01AtanP3 q11EdgeS002G038082F01AtanP4 q11EdgeS002G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb47e5e8acc94edc : q11EdgeS002G038082F01AtanP5 = N3.frac (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP5_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP5 = N3.frac (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb47e5e8acc94edc
  have hBridge2 : q11EdgeS002G038082F01AtanP4 = N3.frac (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ffa31f4172628f7
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (138599815123325640733951121008666929516484435901637680551258052830675473917133035548801 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP4 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP4 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 4 q11EdgeS002G038082F01AtanP4 q11EdgeS002G038082F01AtanP5 q11EdgeS002G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0ea49700592fc9a3 : q11EdgeS002G038082F01AtanP6 = N3.frac (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanP6_exact : (q11EdgeS002G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G038082F01AtanP6 = N3.frac (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ea49700592fc9a3
  have hBridge2 : q11EdgeS002G038082F01AtanP5 = N3.frac (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb47e5e8acc94edc
  have hBridge3 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58576083601 : Int) * (58576083601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3431157570031341127201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F01AtanDown ^ 2) = (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanDown) := pow_two q11EdgeS002G038082F01AtanDown
  have hBridge10 : (q11EdgeS002G038082F01AtanDown ^ 2) = N3.frac (3431157570031341127201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475557804865343130215211977267261159901991185692502143152620798663803662978450345763135479773944226984036001 : Int) * (3431157570031341127201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F01AtanP5 * (q11EdgeS002G038082F01AtanDown ^ 2)) = N3.frac (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F01AtanP5 * (q11EdgeS002G038082F01AtanDown ^ 2)) = q11EdgeS002G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F01AtanDown ^ 2) 5 q11EdgeS002G038082F01AtanP5 q11EdgeS002G038082F01AtanP6 q11EdgeS002G038082F01AtanP5_exact hBridge19
def q11EdgeS002G038082F01AtanSeries : QI := ⟨((1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Rat) / (6435 * 2 ^ 520)), ((1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082F01AtanShifted : QI := ⟨((1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Rat) / (6435 * 2 ^ 520)), ((1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G038082F01AtanPositive : QI := ⟨((639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Rat) / (122737884521484375 * 2 ^ 520)), ((639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G038082F01AtanValue : QI := ⟨((6517922129 : Rat) / 4294967296), ((834294032513 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_54c9109a5d5794bd : q11EdgeS002G038082F01AtanSeries.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_231d3e4510167687 : q11EdgeS002G038082F01AtanSeries.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanSeries_exact : atser q11EdgeS002G038082F01AtanRatio = q11EdgeS002G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082F01AtanRatio q11EdgeS002G038082F01AtanDown q11EdgeS002G038082F01AtanUp q11EdgeS002G038082F01AtanH0 q11EdgeS002G038082F01AtanP6 q11EdgeS002G038082F01AtanSeries
    q11EdgeS002G038082F01AtanDown_exact q11EdgeS002G038082F01AtanUp_exact q11EdgeS002G038082F01AtanH0_exact q11EdgeS002G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01AtanDown = N3.frac (58576083601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F01AtanUp = N3.frac (29288041801) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082F01AtanH0 = N3.frac (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d48ce51c97d19e9
  have hBridge7 : q11EdgeS002G038082F01AtanP6 = N3.frac (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0ea49700592fc9a3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58576083601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58576083601 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (58576083601 : Int) * (1277006474933367383585664693328964930375531586483403252456242226185754496408200261484089655096122663680621031080281510892979 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (74802038034715238765360530221591476756474282534667990514872153235363106736868392738642095968289736838706863880157389124681730067937379 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) = N3.frac (74802038034715238765360530221591476756474282534667990514872153235363106736868392738642095968289736838706863880157389124681730067937379) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58576083601 : Int) * (1631713762151209429539133360675817507049409467247479527163308039615267222829679132170197075170375483662264742727063858903704363201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) = N3.frac (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat)) = N3.frac (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((74802038034715238765360530221591476756474282534667990514872153235363106736868392738642095968289736838706863880157389124681730067937379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) - ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat))) = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((74802038034715238765360530221591476756474282534667990514872153235363106736868392738642095968289736838706863880157389124681730067937379 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (95579401744671473147943794636034772151945615791169232139653882108219312720426380630006592435825595649561629218975249324409054987450243966801 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1175591496819516256989347414385733748392958680673253278969241212652149194264240303366238358126256422318515052666411784282783642546822605141992718950229766751647 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) + ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat))) = N3.frac (1175591496819516256989347414385733748392958680673253278969241212652149194264240303366238358126256422318515052666411784282783642546822605141992718950229766751647) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29288041801 : Int) * 1099511627776 - (58576083601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082F01AtanUp - q11EdgeS002G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1175591496819516256989347414385733748392958680673253278969241212652149194264240303366238358126256422318515052666411784282783642546822605141992718950229766751647 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) + ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F01AtanUp - q11EdgeS002G038082F01AtanDown)) = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082F01AtanSeries.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c9109a5d5794bd
  have hBridge52 : q11EdgeS002G038082F01AtanSeries.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_231d3e4510167687
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) - ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat))) = q11EdgeS002G038082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanH0) + ((q11EdgeS002G038082F01AtanDown * q11EdgeS002G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F01AtanUp - q11EdgeS002G038082F01AtanDown)) = q11EdgeS002G038082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_488757499d434ddb : q11EdgeS002G038082F01AtanShifted.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe731835d5d73758 : q11EdgeS002G038082F01AtanShifted.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanShifted_exact : atanS q11EdgeS002G038082F01AtanReduced = q11EdgeS002G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082F01AtanReduced q11EdgeS002G038082F01AtanRatio q11EdgeS002G038082F01AtanIndex q11EdgeS002G038082F01AtanSeries q11EdgeS002G038082F01AtanShifted
    q11EdgeS002G038082F01AtanIndex_exact q11EdgeS002G038082F01AtanRatio_exact q11EdgeS002G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01AtanSeries.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54c9109a5d5794bd
  have hBridge5 : q11EdgeS002G038082F01AtanSeries.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_231d3e4510167687
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082F01AtanSeries.lo) = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082F01AtanSeries.hi) = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082F01AtanShifted.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_488757499d434ddb
  have hBridge17 : q11EdgeS002G038082F01AtanShifted.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe731835d5d73758
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082F01AtanSeries.lo) = q11EdgeS002G038082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082F01AtanSeries.hi) = q11EdgeS002G038082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0f9497d5c8677826 : q11EdgeS002G038082F01AtanPositive.lo = N3.frac (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_565cb27113defce5 : q11EdgeS002G038082F01AtanPositive.hi = N3.frac (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F01AtanPositive_exact : atanP q11EdgeS002G038082F01AtanMagnitude = q11EdgeS002G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082F01AtanMagnitude q11EdgeS002G038082F01AtanReduced q11EdgeS002G038082F01AtanShifted q11EdgeS002G038082F01AtanPositive
    q11EdgeS002G038082F01AtanReduced_exact q11EdgeS002G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01AtanMagnitude = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (4897014974757449593309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4636128276232449593308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082F01AtanShifted.lo = N3.frac (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_488757499d434ddb
  have hBridge24 : q11EdgeS002G038082F01AtanShifted.hi = N3.frac (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe731835d5d73758
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1175591496839604708910630824394674326566677705850745508017290302007927869299429570505543549891730592091728623500825270584549894165154812865488939066175744034207 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F01AtanShifted.hi) = N3.frac (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1175591496819516162365739687160975331928601990998828848543081579394609376006897016229118764904139598611988541199072091216770715761325773977028281374488239618657 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F01AtanShifted.lo) = N3.frac (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082F01AtanPositive.lo = N3.frac (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f9497d5c8677826
  have hBridge46 : q11EdgeS002G038082F01AtanPositive.hi = N3.frac (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_565cb27113defce5
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F01AtanShifted.hi) = q11EdgeS002G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F01AtanShifted.lo) = q11EdgeS002G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082F01AtanValue_exact : atanI q11EdgeS002G038082F01AtanArgument = q11EdgeS002G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082F01AtanArgument q11EdgeS002G038082F01AtanMagnitude q11EdgeS002G038082F01AtanPositive q11EdgeS002G038082F01AtanValue
    q11EdgeS002G038082F01AtanMagnitude_exact q11EdgeS002G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01AtanArgument = N3.frac (4897014974757449593309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (4897014974757449593309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897014974757449593309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F01AtanPositive.lo = N3.frac (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f9497d5c8677826
  have hBridge10 : q11EdgeS002G038082F01AtanPositive.hi = N3.frac (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_565cb27113defce5
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1668588065024 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 332924196246842239103296624265562089230983923344003502979674931848995805989924550697023126797518120040086161144905479567944105718373966818533951420938117988587535535676850176 rfl
  have hInt13 : (639330885327869707723505673404593223129723754561450466884930093753474554240547643953918487148043650627361940739412229181429061451347778120524733065466884145634622388377999901 : Int) * 1099511627776 < ((1668588065024 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88361174989391219567400889716149921659297907981738935426824667224976613607357064516453734084825744985232955102311501570942155199081483267429430079814573211412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G038082F01AtanPositive.lo) = N3.frac (1668588065024) 1099511627776 := root129_rdn_cert (1668588065024 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1668588065026 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 332926182963764984182699748187012917628712815460938851534663063949504667832344828876192493135655131013912894333436178702663167240476584092317368000882146403696921888300204031 rfl
  have hInt17 : (639330885328252866343487984073367831330328136961145645352814744231921017235431486139436221884495768265344533522785000053945244023013341459608077671363508632994332789534107107 : Int) * 1099511627776 ≤ (1668588065026 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88359188272468474487997765794699093261569015864803586871836535124467751764936786337284367746688734011406221913780802436223093676978865993646013499870544796303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G038082F01AtanPositive.hi) = N3.frac (1668588065026) 1099511627776 := root129_rup_cert (1668588065026 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082F01AtanValue.lo = N3.frac (6517922129) (4294967296) := rfl
  have hBridge20 : q11EdgeS002G038082F01AtanValue.hi = N3.frac (834294032513) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668588065024 : Int) * 4294967296 = (6517922129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082F01AtanPositive.lo) = q11EdgeS002G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668588065026 : Int) * 549755813888 = (834294032513 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082F01AtanPositive.hi) = q11EdgeS002G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082F01 : EV := ⟨⟨((938713935843 : Rat) / 549755813888), ((1877427871691 : Rat) / 1099511627776)⟩, ⟨((2987652963061 : Rat) / 2199023255552), ((2987652963063 : Rat) / 2199023255552)⟩, ⟨((6517922129 : Rat) / 4294967296), ((834294032513 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G038082F01AtU_exact : edge q11EdgeS002G038082F01U q11EdgeS002G038082Y = q11EdgeS002G038082F01 := by
  refine q11Edge082_exact q11EdgeS002G038082F01U q11EdgeS002G038082Y q11EdgeS002G038082F01LogArgument q11EdgeS002G038082F01AtanArgument q11EdgeS002G038082F01LogValue q11EdgeS002G038082F01AtanValue q11EdgeS002G038082F01
    q11EdgeS002G038082F01LogArgument_exact q11EdgeS002G038082F01AtanArgument_exact q11EdgeS002G038082F01LogValue_exact q11EdgeS002G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F01U = N3.frac (4897014974757449593309) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (4897014974757449593309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4897014974757449593309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082F01LogValue.lo = N3.frac (2987652963061) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G038082F01LogValue.hi = N3.frac (2987652963063) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2987652963061 : Int) * (2199023255552 : Int) = (2987652963061 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) = N3.frac (2987652963061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2987652963063 : Int) * (2199023255552 : Int) = (2987652963063 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) = N3.frac (2987652963063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082F01AtanValue.lo = N3.frac (6517922129) (4294967296) := rfl
  have hBridge37 : q11EdgeS002G038082F01AtanValue.hi = N3.frac (834294032513) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2987652963061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788629707509 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (788629707509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4897014974757449593309 : Int) * (788629707509 : Int) * (2771611530113881987140980572160000 : Int) = (3861931487210160490990087673457281 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (3861931487210160490990087673457281) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16916574280480236737921024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (6517922129 : Int) * (16916574280480236737921024 : Int) = (5313872454618278624140625 : Int) * 252076600201133441 * 4294967296 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.lo) = N3.frac (5313872454618278624140625) (16916574280480236737921024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16916574280480236737921024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3861931487210160490990087673457281 : Int) * 16916574280480236737921024 + (5313872454618278624140625 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (4732556350174819260769287673457281 : Int) * 2771611530113881987140980572160000 * 16916574280480236737921024 := rfl
  have hBridge57 : ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.lo)) = N3.frac (4732556350174819260769287673457281) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2987652963063 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (788629707511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (788629707511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4897014974757449593309 : Int) * (788629707511 : Int) * (2771611530113881987140980572160000 : Int) = (3861931487219954520939602572643899 : Int) * 1260383001005667205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (3861931487219954520939602572643899) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (834294032513 : Int) * (2165321507901470302453891072 : Int) = (680175674191954934822890625 : Int) * 252076600201133441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.hi) = N3.frac (680175674191954934822890625) (2165321507901470302453891072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2165321507901470302453891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2771611530113881987140980572160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3861931487219954520939602572643899 : Int) * 2165321507901470302453891072 + (680175674191954934822890625 : Int) * 2771611530113881987140980572160000) * (2771611530113881987140980572160000 : Int) = (4732556350185656837512902572643899 : Int) * 2771611530113881987140980572160000 * 2165321507901470302453891072 := rfl
  have hBridge77 : ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.hi)) = N3.frac (4732556350185656837512902572643899) (2771611530113881987140980572160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1877427871686 : Int) * 2771611530113881987140980572160000 ≤ (4732556350174819260769287673457281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277631253572932209603638047277056 rfl
  have hInt80 : (4732556350174819260769287673457281 : Int) * 1099511627776 < ((1877427871686 : Int)+1) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2493980276540949777537342524882943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.lo))) = N3.frac (1877427871686) 1099511627776 := root129_rdn_cert (1877427871686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2771611530113881987140980572160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1877427871691 : Int)-1) * 2771611530113881987140980572160000 < (4732556350185656837512902572643899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1107226779636743480204211334938623 rfl
  have hInt84 : (4732556350185656837512902572643899 : Int) * 1099511627776 ≤ (1877427871691 : Int) * 2771611530113881987140980572160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1664384750477138506936769237221376 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.hi))) = N3.frac (1877427871691) 1099511627776 := root129_rup_cert (1877427871691 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082F01.g.lo = N3.frac (938713935843) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1877427871686 : Int) * 549755813888 = (938713935843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.lo))) = q11EdgeS002G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082F01.g.hi = N3.frac (1877427871691) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1877427871691 : Int) * 1099511627776 = (1877427871691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F01AtanValue.hi))) = q11EdgeS002G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082F01.l.lo = N3.frac (2987652963061) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2987652963061 : Int) * 2199023255552 = (2987652963061 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.lo) = q11EdgeS002G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082F01.l.hi = N3.frac (2987652963063) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2987652963063 : Int) * 2199023255552 = (2987652963063 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F01LogValue.hi) = q11EdgeS002G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082F01.a.lo = N3.frac (6517922129) (4294967296) := rfl
  have hInt107 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6517922129 : Int) * 4294967296 = (6517922129 : Int) * 4294967296 := rfl
  have hBridge110 : q11EdgeS002G038082F01AtanValue.lo = q11EdgeS002G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082F01.a.hi = N3.frac (834294032513) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834294032513 : Int) * 549755813888 = (834294032513 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G038082F01AtanValue.hi = q11EdgeS002G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082F01_exact : edge (q11EdgeS002G038082X + frequencyEdge 1) q11EdgeS002G038082Y = q11EdgeS002G038082F01 := by
  rw [q11EdgeS002G038082F01U_exact]
  exact q11EdgeS002G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
