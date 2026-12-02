/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082F03U : Rat := ((34063694881879359 : Rat) / 6529606572111250)
def q11EdgeS004G036082F03LogArgument : Rat := ((1204376429589682728901745830250881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082F03AtanArgument : Rat := ((34063694881879359 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082F03U_exact : q11EdgeS004G036082X + frequencyEdge 3 = q11EdgeS004G036082F03U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 2 + (7 : Int) * 3264803286055625) * (6529606572111250 : Int) = (34063694881879359 : Int) * 3264803286055625 * 2 := rfl
  have hBridge7 : (q11EdgeS004G036082X + frequencyEdge 3) = N3.frac (34063694881879359) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082F03U = N3.frac (34063694881879359) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34063694881879359 : Int) * 6529606572111250 = (34063694881879359 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X + frequencyEdge 3) = q11EdgeS004G036082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082F03LogArgument_exact : q11EdgeS004G036082F03U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082F03LogArgument := by
  have hBridge1 : q11EdgeS004G036082F03U = N3.frac (34063694881879359) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34063694881879359 : Int) * (34063694881879359 : Int) * (42635761986558428646282376562500 : Int) = (1160335309005774037495495830250881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082F03U * q11EdgeS004G036082F03U) = N3.frac (1160335309005774037495495830250881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03U ^ 2) = (q11EdgeS004G036082F03U * q11EdgeS004G036082F03U) := pow_two q11EdgeS004G036082F03U
  have hBridge8 : (q11EdgeS004G036082F03U ^ 2) = N3.frac (1160335309005774037495495830250881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1160335309005774037495495830250881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082F03U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082F03LogArgument = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 = (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082F03U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082F03AtanArgument_exact : q11EdgeS004G036082F03U / q11EdgeS004G036082Y = q11EdgeS004G036082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G036082F03U = N3.frac (34063694881879359) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34063694881879359 : Int) * 5223685257689 * (6636348437500000 : Int) = (34063694881879359 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082F03U / q11EdgeS004G036082Y) = N3.frac (34063694881879359) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082F03AtanArgument = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34063694881879359 : Int) * 6636348437500000 = (34063694881879359 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082F03U / q11EdgeS004G036082Y) = q11EdgeS004G036082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082F03LogK : Int := 5
def q11EdgeS004G036082F03LogDown : Rat := ((970595037807 : Rat) / 1099511627776)
def q11EdgeS004G036082F03LogUp : Rat := ((60662189863 : Rat) / 68719476736)
def q11EdgeS004G036082F03LogY : Rat := ((-128916589969 : Rat) / 2070106665583)
theorem q11EdgeS004G036082F03LogK_exact : logRed q11EdgeS004G036082F03LogArgument = q11EdgeS004G036082F03LogK := by
  have hBridge1 : q11EdgeS004G036082F03LogArgument = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (18162651269454197485130585674021 : Int) * 1204376429589682728901745830250881 + (-513059180100594578064932150072025 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082F03LogArgument.num = (1204376429589682728901745830250881 : Int) ∧ q11EdgeS004G036082F03LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (18162651269454197485130585674021) (-513059180100594578064932150072025) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 109 ≤ 1204376429589682728901745830250881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1204376429589682728901745830250881 : Nat) < 2 ^ (109 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1204376429589682728901745830250881 = 109 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1204376429589682728901745830250881 : Int) * 1 * (682172191784934858340518025000000 : Int) = (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082F03LogArgument / pow2z (4 : Int)) = N3.frac (1204376429589682728901745830250881) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (682172191784934858340518025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 682172191784934858340518024999999 rfl
  have hInt41 : (4 : Int) * 682172191784934858340518025000000 < (1204376429589682728901745830250881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 884440521629308753343165390752642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (109 : Int) - 105 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G036082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1204376429589682728901745830250881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082F03LogArgument (4) he hBridge42
theorem q11EdgeS004G036082F03LogDown_exact : rdn (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK) = q11EdgeS004G036082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogArgument = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204376429589682728901745830250881 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK) = N3.frac (1204376429589682728901745830250881) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (970595037807 : Int) * 1364344383569869716681036050000000 ≤ (1204376429589682728901745830250881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 433301742057715077686808418070656 rfl
  have hInt18 : (1204376429589682728901745830250881 : Int) * 1099511627776 < ((970595037807 : Int)+1) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 931042641512154638994227631929343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK)) = N3.frac (970595037807) 1099511627776 := root129_rdn_cert (970595037807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F03LogDown = N3.frac (970595037807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (970595037807 : Int) * 1099511627776 = (970595037807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK)) = q11EdgeS004G036082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F03LogUp_exact : rup (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK) = q11EdgeS004G036082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G036082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogArgument = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1364344383569869716681036050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204376429589682728901745830250881 : Int) * 1 * (1364344383569869716681036050000000 : Int) = (1204376429589682728901745830250881 : Int) * 42635761986558428646282376562500 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK) = N3.frac (1204376429589682728901745830250881) (1364344383569869716681036050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1364344383569869716681036050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((970595037808 : Int)-1) * 1364344383569869716681036050000000 < (1204376429589682728901745830250881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433301742057715077686808418070655 rfl
  have hInt18 : (1204376429589682728901745830250881 : Int) * 1099511627776 ≤ (970595037808 : Int) * 1364344383569869716681036050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 931042641512154638994227631929344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK)) = N3.frac (970595037808) 1099511627776 := root129_rup_cert (970595037808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F03LogUp = N3.frac (60662189863) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (970595037808 : Int) * 68719476736 = (60662189863 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082F03LogArgument / pow2z q11EdgeS004G036082F03LogK)) = q11EdgeS004G036082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F03LogY_exact : logCoordinate q11EdgeS004G036082F03LogDown = q11EdgeS004G036082F03LogY := by
  have hBridge1 : q11EdgeS004G036082F03LogDown = N3.frac (970595037807) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((970595037807 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-128916589969 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082F03LogDown - (1 : Rat)) = N3.frac (-128916589969) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((970595037807 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2070106665583 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082F03LogDown + (1 : Rat)) = N3.frac (2070106665583) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-128916589969 : Int) * 1099511627776 * (2070106665583 : Int) = (-128916589969 : Int) * 1099511627776 * (2070106665583 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082F03LogDown - (1 : Rat)) / (q11EdgeS004G036082F03LogDown + (1 : Rat))) = N3.frac (-128916589969) (2070106665583) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082F03LogDown = ((q11EdgeS004G036082F03LogDown - (1 : Rat)) / (q11EdgeS004G036082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082F03LogDown = N3.frac (-128916589969) (2070106665583) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt23 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-128916589969 : Int) * 2070106665583 = (-128916589969 : Int) * 2070106665583 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082F03LogDown = q11EdgeS004G036082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082F03LogH0 : Rat := ((5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172 : Rat) / 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785)
def q11EdgeS004G036082F03LogH1 : Rat := ((390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067 : Rat) / 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065)
def q11EdgeS004G036082F03LogH2 : Rat := ((54688323173043928828372631230224646801970098920094452536323670085608941079392 : Rat) / 272683953192864616402404969468011053298994920542832135028385129056030641508585)
def q11EdgeS004G036082F03LogH3 : Rat := ((1823552470999358295378609077141154012774594184437935 : Rat) / 12726357812612528117752172676257066221141939184958453)
def q11EdgeS004G036082F03LogH4 : Rat := ((47288333060325950006817428 : Rat) / 424248819082225493076259011)
def q11EdgeS004G036082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F03LogP1 : Rat := ((16619487169235271420961 : Rat) / 4285341606891166596729889)
def q11EdgeS004G036082F03LogP2 : Rat := ((276207353768375815284842826940339008070163521 : Rat) / 18364152687752565826482211654050600607708425952321)
def q11EdgeS004G036082F03LogP3 : Rat := ((4590424572001949356697322838643783507992071859391086666973296963681 : Rat) / 78696667588128316422050496238964228946318880387541741710933659179229622369)
def q11EdgeS004G036082F03LogP4 : Rat := ((76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441 : Rat) / 337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041)
def q11EdgeS004G036082F03LogP5 : Rat := ((1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801 : Rat) / 1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449)
def q11EdgeS004G036082F03LogP6 : Rat := ((21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761 : Rat) / 6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161)
theorem q11EdgeS004G036082F03LogH6_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 6 0 = q11EdgeS004G036082F03LogH6 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082F03LogH5_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 5 1 = q11EdgeS004G036082F03LogH5 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4285341606891166596729889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH6)) = q11EdgeS004G036082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 5 0 q11EdgeS004G036082F03LogH6 q11EdgeS004G036082F03LogH5 q11EdgeS004G036082F03LogH6_exact hBridge32
theorem q11EdgeS004G036082F03LogH4_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 4 2 = q11EdgeS004G036082F03LogH4 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH4 = N3.frac (47288333060325950006817428) (424248819082225493076259011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47138757675802832564028779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (1 : Int) * (47138757675802832564028779 : Int) = (16619487169235271420961 : Int) * 4285341606891166596729889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH5) = N3.frac (16619487169235271420961) (47138757675802832564028779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47138757675802832564028779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424248819082225493076259011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47138757675802832564028779 + (16619487169235271420961 : Int) * 9) * (424248819082225493076259011 : Int) = (47288333060325950006817428 : Int) * 9 * 47138757675802832564028779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH5)) = N3.frac (47288333060325950006817428) (424248819082225493076259011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424248819082225493076259011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424248819082225493076259011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47288333060325950006817428 : Int) * 424248819082225493076259011 = (47288333060325950006817428 : Int) * 424248819082225493076259011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH5)) = q11EdgeS004G036082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 4 1 q11EdgeS004G036082F03LogH5 q11EdgeS004G036082F03LogH4 q11EdgeS004G036082F03LogH5_exact hBridge32
theorem q11EdgeS004G036082F03LogH3_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 3 3 = q11EdgeS004G036082F03LogH3 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH3 = N3.frac (1823552470999358295378609077141154012774594184437935) (12726357812612528117752172676257066221141939184958453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH4 = N3.frac (47288333060325950006817428) (424248819082225493076259011) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424248819082225493076259011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1818051116087504016821738953751009460163134169279779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (47288333060325950006817428 : Int) * (1818051116087504016821738953751009460163134169279779 : Int) = (785907844550611222410017627163507515922859308308 : Int) * 4285341606891166596729889 * 424248819082225493076259011 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH4) = N3.frac (785907844550611222410017627163507515922859308308) (1818051116087504016821738953751009460163134169279779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1818051116087504016821738953751009460163134169279779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12726357812612528117752172676257066221141939184958453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1818051116087504016821738953751009460163134169279779 + (785907844550611222410017627163507515922859308308 : Int) * 7) * (12726357812612528117752172676257066221141939184958453 : Int) = (1823552470999358295378609077141154012774594184437935 : Int) * 7 * 1818051116087504016821738953751009460163134169279779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH4)) = N3.frac (1823552470999358295378609077141154012774594184437935) (12726357812612528117752172676257066221141939184958453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12726357812612528117752172676257066221141939184958453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12726357812612528117752172676257066221141939184958453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1823552470999358295378609077141154012774594184437935 : Int) * 12726357812612528117752172676257066221141939184958453 = (1823552470999358295378609077141154012774594184437935 : Int) * 12726357812612528117752172676257066221141939184958453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH4)) = q11EdgeS004G036082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 3 2 q11EdgeS004G036082F03LogH4 q11EdgeS004G036082F03LogH3 q11EdgeS004G036082F03LogH4_exact hBridge32
theorem q11EdgeS004G036082F03LogH2_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 2 4 = q11EdgeS004G036082F03LogH2 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH2 = N3.frac (54688323173043928828372631230224646801970098920094452536323670085608941079392) (272683953192864616402404969468011053298994920542832135028385129056030641508585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH3 = N3.frac (1823552470999358295378609077141154012774594184437935) (12726357812612528117752172676257066221141939184958453) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12726357812612528117752172676257066221141939184958453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54536790638572923280480993893602210659798984108566427005677025811206128301717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (1823552470999358295378609077141154012774594184437935 : Int) * (54536790638572923280480993893602210659798984108566427005677025811206128301717 : Int) = (30306506894201109578327467324487228434222962305605106129328854880562555535 : Int) * 4285341606891166596729889 * 12726357812612528117752172676257066221141939184958453 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH3) = N3.frac (30306506894201109578327467324487228434222962305605106129328854880562555535) (54536790638572923280480993893602210659798984108566427005677025811206128301717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54536790638572923280480993893602210659798984108566427005677025811206128301717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (272683953192864616402404969468011053298994920542832135028385129056030641508585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54536790638572923280480993893602210659798984108566427005677025811206128301717 + (30306506894201109578327467324487228434222962305605106129328854880562555535 : Int) * 5) * (272683953192864616402404969468011053298994920542832135028385129056030641508585 : Int) = (54688323173043928828372631230224646801970098920094452536323670085608941079392 : Int) * 5 * 54536790638572923280480993893602210659798984108566427005677025811206128301717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH3)) = N3.frac (54688323173043928828372631230224646801970098920094452536323670085608941079392) (272683953192864616402404969468011053298994920542832135028385129056030641508585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (272683953192864616402404969468011053298994920542832135028385129056030641508585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (272683953192864616402404969468011053298994920542832135028385129056030641508585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54688323173043928828372631230224646801970098920094452536323670085608941079392 : Int) * 272683953192864616402404969468011053298994920542832135028385129056030641508585 = (54688323173043928828372631230224646801970098920094452536323670085608941079392 : Int) * 272683953192864616402404969468011053298994920542832135028385129056030641508585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH3)) = q11EdgeS004G036082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 2 3 q11EdgeS004G036082F03LogH3 q11EdgeS004G036082F03LogH2 q11EdgeS004G036082F03LogH3_exact hBridge32
theorem q11EdgeS004G036082F03LogH1_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 1 5 = q11EdgeS004G036082F03LogH1 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH1 = N3.frac (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067) (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH2 = N3.frac (54688323173043928828372631230224646801970098920094452536323670085608941079392) (272683953192864616402404969468011053298994920542832135028385129056030641508585) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (272683953192864616402404969468011053298994920542832135028385129056030641508585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (54688323173043928828372631230224646801970098920094452536323670085608941079392 : Int) * (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) = (908891885281395541339384577308612583355636341108514359742675094863321168148692138405963080953935712 : Int) * 4285341606891166596729889 * 272683953192864616402404969468011053298994920542832135028385129056030641508585 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH2) = N3.frac (908891885281395541339384577308612583355636341108514359742675094863321168148692138405963080953935712) (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 + (908891885281395541339384577308612583355636341108514359742675094863321168148692138405963080953935712 : Int) * 3) * (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) = (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067 : Int) * 3 * 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH2)) = N3.frac (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067) (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067 : Int) * 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 = (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067 : Int) * 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH2)) = q11EdgeS004G036082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 1 4 q11EdgeS004G036082F03LogH2 q11EdgeS004G036082F03LogH1 q11EdgeS004G036082F03LogH2_exact hBridge32
theorem q11EdgeS004G036082F03LogH0_exact : hsum (q11EdgeS004G036082F03LogY ^ 2) 0 6 = q11EdgeS004G036082F03LogH0 := by
  have hBridge1 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt2 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge6 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge8 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F03LogH0 = N3.frac (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172) (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F03LogH1 = N3.frac (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067) (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065) := rfl
  have hInt19 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16619487169235271420961 : Int) * (390423521934930100056070572484839018458586567342355063210991033117607706604557498876402345789860468067 : Int) * (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) = (6488638713365216347575980216790668143665638438324112572907512607753978183604568884460919330015366560145374880551043654952387 : Int) * 4285341606891166596729889 * 1168543890148946113544193563722591217625692793003739646553745074068233156309226420213989148126719597065 := rfl
  have hBridge23 : ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH1) = N3.frac (6488638713365216347575980216790668143665638438324112572907512607753978183604568884460919330015366560145374880551043654952387) (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 + (6488638713365216347575980216790668143665638438324112572907512607753978183604568884460919330015366560145374880551043654952387 : Int) * 1) * (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) = (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172 : Int) * 1 * 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH1)) = N3.frac (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172) (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172 : Int) * 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 = (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172 : Int) * 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F03LogY ^ 2) * q11EdgeS004G036082F03LogH1)) = q11EdgeS004G036082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 0 5 q11EdgeS004G036082F03LogH1 q11EdgeS004G036082F03LogH0 q11EdgeS004G036082F03LogH1_exact hBridge32
theorem q11EdgeS004G036082F03LogP0_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F03LogP0 := by
  have hBridge1 : q11EdgeS004G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082F03LogP1_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F03LogP1 := by
  have hBridge1 : q11EdgeS004G036082F03LogP1 = N3.frac (16619487169235271420961) (4285341606891166596729889) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (16619487169235271420961 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 1 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP0 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16619487169235271420961 : Int) * 4285341606891166596729889 = (16619487169235271420961 : Int) * 4285341606891166596729889 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP0 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 0 q11EdgeS004G036082F03LogP0 q11EdgeS004G036082F03LogP1 q11EdgeS004G036082F03LogP0_exact hBridge19
theorem q11EdgeS004G036082F03LogP2_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F03LogP2 := by
  have hBridge1 : q11EdgeS004G036082F03LogP2 = N3.frac (276207353768375815284842826940339008070163521) (18364152687752565826482211654050600607708425952321) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP1 = N3.frac (16619487169235271420961) (4285341606891166596729889) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18364152687752565826482211654050600607708425952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16619487169235271420961 : Int) * (16619487169235271420961 : Int) * (18364152687752565826482211654050600607708425952321 : Int) = (276207353768375815284842826940339008070163521 : Int) * 4285341606891166596729889 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP1 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (276207353768375815284842826940339008070163521) (18364152687752565826482211654050600607708425952321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18364152687752565826482211654050600607708425952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18364152687752565826482211654050600607708425952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (276207353768375815284842826940339008070163521 : Int) * 18364152687752565826482211654050600607708425952321 = (276207353768375815284842826940339008070163521 : Int) * 18364152687752565826482211654050600607708425952321 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP1 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 1 q11EdgeS004G036082F03LogP1 q11EdgeS004G036082F03LogP2 q11EdgeS004G036082F03LogP1_exact hBridge19
theorem q11EdgeS004G036082F03LogP3_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F03LogP3 := by
  have hBridge1 : q11EdgeS004G036082F03LogP3 = N3.frac (4590424572001949356697322838643783507992071859391086666973296963681) (78696667588128316422050496238964228946318880387541741710933659179229622369) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP2 = N3.frac (276207353768375815284842826940339008070163521) (18364152687752565826482211654050600607708425952321) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (18364152687752565826482211654050600607708425952321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78696667588128316422050496238964228946318880387541741710933659179229622369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (276207353768375815284842826940339008070163521 : Int) * (16619487169235271420961 : Int) * (78696667588128316422050496238964228946318880387541741710933659179229622369 : Int) = (4590424572001949356697322838643783507992071859391086666973296963681 : Int) * 18364152687752565826482211654050600607708425952321 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP2 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (4590424572001949356697322838643783507992071859391086666973296963681) (78696667588128316422050496238964228946318880387541741710933659179229622369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78696667588128316422050496238964228946318880387541741710933659179229622369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78696667588128316422050496238964228946318880387541741710933659179229622369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4590424572001949356697322838643783507992071859391086666973296963681 : Int) * 78696667588128316422050496238964228946318880387541741710933659179229622369 = (4590424572001949356697322838643783507992071859391086666973296963681 : Int) * 78696667588128316422050496238964228946318880387541741710933659179229622369 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP2 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 2 q11EdgeS004G036082F03LogP2 q11EdgeS004G036082F03LogP3 q11EdgeS004G036082F03LogP2_exact hBridge19
theorem q11EdgeS004G036082F03LogP4_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F03LogP4 := by
  have hBridge1 : q11EdgeS004G036082F03LogP4 = N3.frac (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441) (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP3 = N3.frac (4590424572001949356697322838643783507992071859391086666973296963681) (78696667588128316422050496238964228946318880387541741710933659179229622369) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (78696667588128316422050496238964228946318880387541741710933659179229622369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4590424572001949356697322838643783507992071859391086666973296963681 : Int) * (16619487169235271420961 : Int) * (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 : Int) = (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441 : Int) * 78696667588128316422050496238964228946318880387541741710933659179229622369 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP3 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441) (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441 : Int) * 337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 = (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441 : Int) * 337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP3 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 3 q11EdgeS004G036082F03LogP3 q11EdgeS004G036082F03LogP4 q11EdgeS004G036082F03LogP3_exact hBridge19
theorem q11EdgeS004G036082F03LogP5_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F03LogP5 := by
  have hBridge1 : q11EdgeS004G036082F03LogP5 = N3.frac (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801) (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP4 = N3.frac (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441) (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76290502275728709688488150015103156358920328288910689061011047305879747474777255679117441 : Int) * (16619487169235271420961 : Int) * (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 : Int) = (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801 : Int) * 337242103939089787458641721132060957467732407793287055282466110842202931113773858647615915765287041 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP4 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801) (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801 : Int) * 1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 = (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801 : Int) * 1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP4 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 4 q11EdgeS004G036082F03LogP4 q11EdgeS004G036082F03LogP5 q11EdgeS004G036082F03LogP4_exact hBridge19
theorem q11EdgeS004G036082F03LogP6_exact : (q11EdgeS004G036082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F03LogP6 := by
  have hBridge1 : q11EdgeS004G036082F03LogP6 = N3.frac (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761) (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161) := rfl
  have hBridge2 : q11EdgeS004G036082F03LogP5 = N3.frac (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801) (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449) := rfl
  have hBridge3 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hInt4 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge8 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge10 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge9.trans hBridge8
  have hInt11 : (1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1267909023705987565668993893934707718036340607898378270400742382421526189336993870890707388394204496398468080801 : Int) * (16619487169235271420961 : Int) * (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 : Int) = (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761 : Int) * 1445197619605696854007640511044549780847910666717510375380367343175873559374675622576180370049258214412351166432892029068449 * 4285341606891166596729889 := rfl
  have hBridge15 : (q11EdgeS004G036082F03LogP5 * (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761) (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761 : Int) * 6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 = (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761 : Int) * 6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 := rfl
  have hBridge19 : (q11EdgeS004G036082F03LogP5 * (q11EdgeS004G036082F03LogY ^ 2)) = q11EdgeS004G036082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03LogY ^ 2) 5 q11EdgeS004G036082F03LogP5 q11EdgeS004G036082F03LogP6 q11EdgeS004G036082F03LogP5_exact hBridge19
def q11EdgeS004G036082F03LogPositive : QI := ⟨((1836747281371 : Rat) / 549755813888), ((459186820343 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082F03LogPositive_exact : logPos q11EdgeS004G036082F03LogArgument q11EdgeS004G036082F03LogK = q11EdgeS004G036082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082F03LogArgument q11EdgeS004G036082F03LogK q11EdgeS004G036082F03LogDown q11EdgeS004G036082F03LogUp q11EdgeS004G036082F03LogY q11EdgeS004G036082F03LogH0 q11EdgeS004G036082F03LogP6 q11EdgeS004G036082F03LogPositive
    q11EdgeS004G036082F03LogDown_exact q11EdgeS004G036082F03LogUp_exact q11EdgeS004G036082F03LogY_exact q11EdgeS004G036082F03LogH0_exact q11EdgeS004G036082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03LogDown = N3.frac (970595037807) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F03LogUp = N3.frac (60662189863) (68719476736) := rfl
  have hBridge6 : q11EdgeS004G036082F03LogY = N3.frac (-128916589969) (2070106665583) := rfl
  have hBridge7 : q11EdgeS004G036082F03LogH0 = N3.frac (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172) (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785) := rfl
  have hBridge8 : q11EdgeS004G036082F03LogP6 = N3.frac (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761) (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (970595037807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 970595037806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2070106665583 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070106665582 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-128916589969 : Int) * 1 < (0 : Int) * 2070106665583 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128916589968 rfl
  have hBridge16 : q11EdgeS004G036082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082F03LogY) = N3.frac (128916589969) (2070106665583) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-128916589969) (2070106665583))
  have hInt18 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-128916589969 : Int) * (5014098390647104815484050350986155658781676098614497563265880356712155861416855601110925901550695079498942166570521924377128172 : Int) * (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) = (-646400466291275596074722721357432763858766411695652791362497134474072454144296760913698255336152618830710985257016473847251058271482506668 : Int) * 2070106665583 * 5007609751933739599136474370769364990638010460176173450692972844104401883233251032226464982220679712938796791689970880722175785 := rfl
  have hBridge22 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0) = N3.frac (-646400466291275596074722721357432763858766411695652791362497134474072454144296760913698255336152618830710985257016473847251058271482506668) (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-646400466291275596074722721357432763858766411695652791362497134474072454144296760913698255336152618830710985257016473847251058271482506668 : Int) * (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) = (-1292800932582551192149445442714865527717532823391305582724994268948144908288593521827396510672305237661421970514032947694502116542965013336 : Int) * 1 * 10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) = N3.frac (-1292800932582551192149445442714865527717532823391305582724994268948144908288593521827396510672305237661421970514032947694502116542965013336) (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12820513160823627863784675726680137645524967676347915652102516202375430633679103468936061059446308466546111179696937362350068042031705580061627772320581788434863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128916589969 : Int) * (21071997751239279933765970850245963337675483812859381304290388508293713800305243188939344117239585643854412792013157734602653833069761 : Int) * (12820513160823627863784675726680137645524967676347915652102516202375430633679103468936061059446308466546111179696937362350068042031705580061627772320581788434863 : Int) = (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 2070106665583 * 6193165489476365887368395296840592118699788095772320597918201134717432240207216797157287383886380522203840803175278977278632354086093876534345172161 := rfl
  have hBridge32 : ((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) = N3.frac (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409) (12820513160823627863784675726680137645524967676347915652102516202375430633679103468936061059446308466546111179696937362350068042031705580061627772320581788434863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2070106665583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-128916589969 : Int) * (-128916589969 : Int) * (4285341606891166596729889 : Int) = (16619487169235271420961 : Int) * 2070106665583 * 2070106665583 := rfl
  have hBridge37 : (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) = N3.frac (16619487169235271420961) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082F03LogY ^ 2) = (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogY) := pow_two q11EdgeS004G036082F03LogY
  have hBridge39 : (q11EdgeS004G036082F03LogY ^ 2) = N3.frac (16619487169235271420961) (4285341606891166596729889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4285341606891166596729889 - (16619487169235271420961 : Int) * 1) * (4285341606891166596729889 : Int) = (4268722119721931325308928 : Int) * 1 * 4285341606891166596729889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2)) = N3.frac (4268722119721931325308928) (4285341606891166596729889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12820513160823627863784675726680137645524967676347915652102516202375430633679103468936061059446308466546111179696937362350068042031705580061627772320581788434863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4285341606891166596729889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12770792421259555231289204904281113976114757410947786834431547157216770987245540508322550647562956122176529131081361352929774842376554911209398496667986638667776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4268722119721931325308928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 4285341606891166596729889 * (12770792421259555231289204904281113976114757410947786834431547157216770987245540508322550647562956122176529131081361352929774842376554911209398496667986638667776 : Int) = (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 12820513160823627863784675726680137645524967676347915652102516202375430633679103468936061059446308466546111179696937362350068042031705580061627772320581788434863 * (4268722119721931325308928 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))) = N3.frac (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409) (12770792421259555231289204904281113976114757410947786834431547157216770987245540508322550647562956122176529131081361352929774842376554911209398496667986638667776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12770792421259555231289204904281113976114757410947786834431547157216770987245540508322550647562956122176529131081361352929774842376554911209398496667986638667776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * (6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 : Int) = (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 1 * 12770792421259555231289204904281113976114757410947786834431547157216770987245540508322550647562956122176529131081361352929774842376554911209398496667986638667776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2)))) = N3.frac (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409) (6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G036082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G036082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((60662189863 : Int) * 1099511627776 - (970595037807 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (970595037807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (970595037807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (970595037807 : Int) = (1 : Int) * 1099511627776 * (970595037807 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) / q11EdgeS004G036082F03LogDown) = N3.frac (1) (970595037807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1292800932582551192149445442714865527717532823391305582724994268948144908288593521827396510672305237661421970514032947694502116542965013336 : Int) * 6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 - (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655) * (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) = (-919767989552049397258607845027703818048822182296415853919671167581535782611835592191367291906445685282883869400312274917763718827350342842898587742751252657301363 : Int) * 10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 * 6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) = N3.frac (-919767989552049397258607845027703818048822182296415853919671167581535782611835592191367291906445685282883869400312274917763718827350342842898587742751252657301363) (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-919767989552049397258607845027703818048822182296415853919671167581535782611835592191367291906445685282883869400312274917763718827350342842898587742751252657301363 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) * (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Int) = (469980124108313413260475370012453056577808167361144504658942252232917618524707268269279313067813946942283305423241487129103761853101622046112785953484138825234594656069931906713 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogK : Rat) * L2.lo)) = N3.frac (469980124108313413260475370012453056577808167361144504658942252232917618524707268269279313067813946942283305423241487129103761853101622046112785953484138825234594656069931906713) (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1292800932582551192149445442714865527717532823391305582724994268948144908288593521827396510672305237661421970514032947694502116542965013336 : Int) * 6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 + (2716530093924204312828117142106365158400517036286089589060228435831410257814187783229323421573967926584238198639228733724691247337100551409827409 : Int) * 10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655) * (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) = (-919767989552043122074090880115741185098223916592899948725317346714585053484148821633671741132666425545780033534401865327524862208975438806117239040477495955986573 : Int) * 10366286326116467467924214025827908203095947845492373832758281074998531462432571009355120300872164659219546248201343863394149129291135507655 * 6385396210629777615644602452140556988057378705473893417215773578608385493622770254161275323781478061088264565540680676464887421188277455604699248333993319333888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) = N3.frac (-919767989552043122074090880115741185098223916592899948725317346714585053484148821633671741132666425545780033534401865327524862208975438806117239040477495955986573) (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (970595037807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-919767989552043122074090880115741185098223916592899948725317346714585053484148821633671741132666425545780033534401865327524862208975438806117239040477495955986573 : Int) * 970595037807 + (1 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) * (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) = (-919767989544444553839143941498263650677328280956609862846446066649884809739671907990292550503908588448411862443103742913447546673354632479836312718458068516903053 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 * 970595037807 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) / q11EdgeS004G036082F03LogDown)) = N3.frac (-919767989544444553839143941498263650677328280956609862846446066649884809739671907990292550503908588448411862443103742913447546673354632479836312718458068516903053) (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-919767989544444553839143941498263650677328280956609862846446066649884809739671907990292550503908588448411862443103742913447546673354632479836312718458068516903053 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640) * (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Int) = (469980124108458464138167393607229727665108305462739767332878265701769904050154823365286434490165948038098074633142277683285831631925343765275669709771818238963603295579682490727 : Int) * 7375132623277393146069515832222343321206272404822346896884218483292685245134299643556272998967607160556945573199486181316944971472460461223427631825762283830640640 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) / q11EdgeS004G036082F03LogDown)) + ((q11EdgeS004G036082F03LogK : Rat) * L2.hi)) = N3.frac (469980124108458464138167393607229727665108305462739767332878265701769904050154823365286434490165948038098074633142277683285831631925343765275669709771818238963603295579682490727) (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3673494562742 : Int) * 140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 ≤ (469980124108313413260475370012453056577808167361144504658942252232917618524707268269279313067813946942283305423241487129103761853101622046112785953484138825234594656069931906713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53826802244398771826161457516776074297016163574692015787708133836637790819186104192726956930491412137242752020078578839542872510917091078091054836175576585401709639490011660288 rfl
  have hInt115 : (469980124108313413260475370012453056577808167361144504658942252232917618524707268269279313067813946942283305423241487129103761853101622046112785953484138825234594656069931906713 : Int) * 1099511627776 < ((3673494562742 : Int)+1) * 140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86842689013791252474786033789955022375161578521681483069489026565520664936701874238140676869397335279386001130851562253080742209855851679008623810403446467398290360509988339711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogK : Rat) * L2.lo))) = N3.frac (3673494562742) 1099511627776 := root129_rdn_cert (3673494562742 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3673494562744 : Int)-1) * 140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 < (469980124108458464138167393607229727665108305462739767332878265701769904050154823365286434490165948038098074633142277683285831631925343765275669709771818238963603295579682490727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72642437627703096229510604597975622779444146427999014936547706017244109593532158940188438440835299680397636567121104534205819789371599279127043312424204910734760892489795633151 rfl
  have hInt119 : (469980124108458464138167393607229727665108305462739767332878265701769904050154823365286434490165948038098074633142277683285831631925343765275669709771818238963603295579682490727 : Int) * 1099511627776 ≤ (3673494562744 : Int) * 140669491258190024300947491306731096672177742096373498857197160402158455755887978430867633799888747416628753150930141092623614720772942757099678646579023052800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68027053630486928071436886708755473892733595668374483920649454384914346162355819490679195359053447736231116583809036558417794931401343477972635334154818142065239107510204366848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) / q11EdgeS004G036082F03LogDown)) + ((q11EdgeS004G036082F03LogK : Rat) * L2.hi))) = N3.frac (3673494562744) 1099511627776 := root129_rup_cert (3673494562744 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082F03LogPositive.lo = N3.frac (1836747281371) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G036082F03LogPositive.hi = N3.frac (459186820343) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3673494562742 : Int) * 549755813888 = (1836747281371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogK : Rat) * L2.lo))) = q11EdgeS004G036082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3673494562744 : Int) * 137438953472 = (459186820343 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082F03LogY * q11EdgeS004G036082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F03LogY) * q11EdgeS004G036082F03LogP6) / ((1 : Rat) - (q11EdgeS004G036082F03LogY ^ 2))))) + ((q11EdgeS004G036082F03LogUp - q11EdgeS004G036082F03LogDown) / q11EdgeS004G036082F03LogDown)) + ((q11EdgeS004G036082F03LogK : Rat) * L2.hi))) = q11EdgeS004G036082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082F03LogValue : QI := ⟨((1836747281371 : Rat) / 549755813888), ((459186820343 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082F03LogValue_exact : logI q11EdgeS004G036082F03LogArgument = q11EdgeS004G036082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082F03LogArgument q11EdgeS004G036082F03LogK q11EdgeS004G036082F03LogPositive q11EdgeS004G036082F03LogValue q11EdgeS004G036082F03LogK_exact q11EdgeS004G036082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03LogArgument = N3.frac (1204376429589682728901745830250881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (1204376429589682728901745830250881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204376429589682728901745830250880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F03LogPositive.lo = N3.frac (1836747281371) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G036082F03LogPositive.hi = N3.frac (459186820343) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G036082F03LogValue.lo = N3.frac (1836747281371) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G036082F03LogValue.hi = N3.frac (459186820343) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1836747281371 : Int) * 549755813888 = (1836747281371 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G036082F03LogPositive.lo = q11EdgeS004G036082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (459186820343 : Int) * 137438953472 = (459186820343 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G036082F03LogPositive.hi = q11EdgeS004G036082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082F03AtanMagnitude : Rat := ((34063694881879359 : Rat) / 6636348437500000)
def q11EdgeS004G036082F03AtanReduced : Rat := ((6636348437500000 : Rat) / 34063694881879359)
def q11EdgeS004G036082F03AtanRatio : Rat := ((-7518301131879359 : Rat) / 142891127965017436)
def q11EdgeS004G036082F03AtanDown : Rat := ((-57851453995 : Rat) / 1099511627776)
def q11EdgeS004G036082F03AtanUp : Rat := ((-28925726997 : Rat) / 549755813888)
def q11EdgeS004G036082F03AtanIndex : Nat := 1
theorem q11EdgeS004G036082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082F03AtanArgument = q11EdgeS004G036082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082F03AtanArgument = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (34063694881879359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34063694881879359 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082F03AtanMagnitude = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34063694881879359 : Int) * 6636348437500000 = (34063694881879359 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082F03AtanArgument = q11EdgeS004G036082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082F03AtanMagnitude = q11EdgeS004G036082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G036082F03AtanMagnitude = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (34063694881879359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27427346444379358 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (34063694881879359 : Int) = (6636348437500000 : Int) * 1 * (34063694881879359 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082F03AtanMagnitude) = N3.frac (6636348437500000) (34063694881879359) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082F03AtanReduced = N3.frac (6636348437500000) (34063694881879359) := rfl
  have hInt14 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 34063694881879359 = (6636348437500000 : Int) * 34063694881879359 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082F03AtanMagnitude) = q11EdgeS004G036082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082F03AtanIndex_exact : atIdx q11EdgeS004G036082F03AtanReduced = q11EdgeS004G036082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G036082F03AtanReduced = N3.frac (6636348437500000) (34063694881879359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (34063694881879359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34063694881879358 rfl
  have hInt12 : (1 : Int) * 34063694881879359 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19027092618120641 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (34063694881879359 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34063694881879358 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (6636348437500000 : Int) * 8 < (3 : Int) * 34063694881879359 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49100297145638076 rfl
  have hBridge25 : q11EdgeS004G036082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G036082F03AtanIndex]
theorem q11EdgeS004G036082F03AtanRatio_exact : (q11EdgeS004G036082F03AtanReduced - (q11EdgeS004G036082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082F03AtanReduced * ((q11EdgeS004G036082F03AtanIndex : Rat) / 4)) = q11EdgeS004G036082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G036082F03AtanReduced = N3.frac (6636348437500000) (34063694881879359) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G036082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G036082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G036082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (136254779527517436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 4 - (1 : Int) * 34063694881879359) * (136254779527517436 : Int) = (-7518301131879359 : Int) * 34063694881879359 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082F03AtanReduced - ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-7518301131879359) (136254779527517436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (1 : Int) * (34063694881879359 : Int) = (1659087109375000 : Int) * 34063694881879359 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082F03AtanReduced * ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1659087109375000) (34063694881879359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 34063694881879359 + (1659087109375000 : Int) * 1) * (34063694881879359 : Int) = (35722781991254359 : Int) * 1 * 34063694881879359 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082F03AtanReduced * ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (35722781991254359) (34063694881879359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (136254779527517436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34063694881879359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142891127965017436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35722781991254359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-7518301131879359 : Int) * 34063694881879359 * (142891127965017436 : Int) = (-7518301131879359 : Int) * 136254779527517436 * (35722781991254359 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F03AtanReduced - ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F03AtanReduced * ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-7518301131879359) (142891127965017436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082F03AtanRatio = N3.frac (-7518301131879359) (142891127965017436) := rfl
  have hInt35 : (142891127965017436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (142891127965017436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-7518301131879359 : Int) * 142891127965017436 = (-7518301131879359 : Int) * 142891127965017436 := rfl
  have hBridge38 : ((q11EdgeS004G036082F03AtanReduced - ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F03AtanReduced * ((q11EdgeS004G036082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082F03AtanDown_exact : rdn q11EdgeS004G036082F03AtanRatio = q11EdgeS004G036082F03AtanDown := by
  have hBridge1 : q11EdgeS004G036082F03AtanRatio = N3.frac (-7518301131879359) (142891127965017436) := rfl
  have hInt2 : 0 < (142891127965017436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57851453995 : Int) * 142891127965017436 ≤ (-7518301131879359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139046907981381236 rfl
  have hInt4 : (-7518301131879359 : Int) * 1099511627776 < ((-57851453995 : Int)+1) * 142891127965017436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3844219983636199 rfl
  have hBridge5 : (rdn q11EdgeS004G036082F03AtanRatio) = N3.frac (-57851453995) 1099511627776 := root129_rdn_cert (-57851453995 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57851453995 : Int) * 1099511627776 = (-57851453995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082F03AtanRatio) = q11EdgeS004G036082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082F03AtanUp_exact : rup q11EdgeS004G036082F03AtanRatio = q11EdgeS004G036082F03AtanUp := by
  have hBridge1 : q11EdgeS004G036082F03AtanRatio = N3.frac (-7518301131879359) (142891127965017436) := rfl
  have hInt2 : 0 < (142891127965017436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57851453994 : Int)-1) * 142891127965017436 < (-7518301131879359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139046907981381235 rfl
  have hInt4 : (-7518301131879359 : Int) * 1099511627776 ≤ (-57851453994 : Int) * 142891127965017436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3844219983636200 rfl
  have hBridge5 : (rup q11EdgeS004G036082F03AtanRatio) = N3.frac (-57851453994) 1099511627776 := root129_rup_cert (-57851453994 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F03AtanUp = N3.frac (-28925726997) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57851453994 : Int) * 549755813888 = (-28925726997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082F03AtanRatio) = q11EdgeS004G036082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082F03AtanH0 : Rat := ((1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G036082F03AtanH1 : Rat := ((492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G036082F03AtanH2 : Rat := ((1222009004075550149511841846405693579916066977048282273436672857043647154893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G036082F03AtanH3 : Rat := ((144377824086408472096025406085626428838491905485199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G036082F03AtanH4 : Rat := ((13268062899196900508627711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F03AtanP1 : Rat := ((3346790729335601460025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082F03AtanP2 : Rat := ((11201008185966727151213696556420911673000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082F03AtanP3 : Rat := ((37487430356005625033116991080866858124038544107106200122737515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082F03AtanP4 : Rat := ((125462584382093631692747257010047641236264351885382481540916780133163185068591250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082F03AtanP5 : Rat := ((419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082F03AtanP6 : Rat := ((1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082F03AtanH6_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 6 0 = q11EdgeS004G036082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082F03AtanH5_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 5 1 = q11EdgeS004G036082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3346790729335601460025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH6)) = q11EdgeS004G036082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 5 0 q11EdgeS004G036082F03AtanH6 q11EdgeS004G036082F03AtanH5 q11EdgeS004G036082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_55c21dc662cccd9b : q11EdgeS004G036082F03AtanH4 = N3.frac (13268062899196900508627711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanH4_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 4 2 = q11EdgeS004G036082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH4 = N3.frac (13268062899196900508627711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55c21dc662cccd9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3346790729335601460025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3346790729335601460025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH5) = N3.frac (-3346790729335601460025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3346790729335601460025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13268062899196900508627711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH5)) = N3.frac (13268062899196900508627711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13268062899196900508627711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13268062899196900508627711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH5)) = q11EdgeS004G036082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 4 1 q11EdgeS004G036082F03AtanH5 q11EdgeS004G036082F03AtanH4 q11EdgeS004G036082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7454f71ddb8c6427 : q11EdgeS004G036082F03AtanH3 = N3.frac (144377824086408472096025406085626428838491905485199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanH3_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 3 3 = q11EdgeS004G036082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH3 = N3.frac (144377824086408472096025406085626428838491905485199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7454f71ddb8c6427
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH4 = N3.frac (13268062899196900508627711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_55c21dc662cccd9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3346790729335601460025 : Int) * (13268062899196900508627711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-44405429907273829448484621897941443920773752775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH4) = N3.frac (-44405429907273829448484621897941443920773752775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-44405429907273829448484621897941443920773752775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144377824086408472096025406085626428838491905485199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH4)) = N3.frac (144377824086408472096025406085626428838491905485199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144377824086408472096025406085626428838491905485199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144377824086408472096025406085626428838491905485199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH4)) = q11EdgeS004G036082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 3 2 q11EdgeS004G036082F03AtanH4 q11EdgeS004G036082F03AtanH3 q11EdgeS004G036082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a1cb64272c25a050 : q11EdgeS004G036082F03AtanH2 = N3.frac (1222009004075550149511841846405693579916066977048282273436672857043647154893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanH2_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 2 4 = q11EdgeS004G036082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH2 = N3.frac (1222009004075550149511841846405693579916066977048282273436672857043647154893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1cb64272c25a050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH3 = N3.frac (144377824086408472096025406085626428838491905485199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7454f71ddb8c6427
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3346790729335601460025 : Int) * (144377824086408472096025406085626428838491905485199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-483202363174038177876664321829790310475872697304332908320048090427669975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH3) = N3.frac (-483202363174038177876664321829790310475872697304332908320048090427669975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-483202363174038177876664321829790310475872697304332908320048090427669975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222009004075550149511841846405693579916066977048282273436672857043647154893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH3)) = N3.frac (1222009004075550149511841846405693579916066977048282273436672857043647154893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222009004075550149511841846405693579916066977048282273436672857043647154893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222009004075550149511841846405693579916066977048282273436672857043647154893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH3)) = q11EdgeS004G036082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 2 3 q11EdgeS004G036082F03AtanH3 q11EdgeS004G036082F03AtanH2 q11EdgeS004G036082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7096c47d4df503ce : q11EdgeS004G036082F03AtanH1 = N3.frac (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanH1_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 1 5 = q11EdgeS004G036082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH1 = N3.frac (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7096c47d4df503ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH2 = N3.frac (1222009004075550149511841846405693579916066977048282273436672857043647154893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1cb64272c25a050
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3346790729335601460025 : Int) * (1222009004075550149511841846405693579916066977048282273436672857043647154893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-817961681200936492378449394569219682151711224164169598513198276488658866309051095466005624530465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH2) = N3.frac (-817961681200936492378449394569219682151711224164169598513198276488658866309051095466005624530465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-817961681200936492378449394569219682151711224164169598513198276488658866309051095466005624530465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH2)) = N3.frac (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH2)) = q11EdgeS004G036082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 1 4 q11EdgeS004G036082F03AtanH2 q11EdgeS004G036082F03AtanH1 q11EdgeS004G036082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_05447e0a4bb3cc63 : q11EdgeS004G036082F03AtanH0 = N3.frac (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanH0_exact : hsum (-q11EdgeS004G036082F03AtanDown ^ 2) 0 6 = q11EdgeS004G036082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge8 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (-3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F03AtanH0 = N3.frac (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05447e0a4bb3cc63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F03AtanH1 = N3.frac (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7096c47d4df503ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3346790729335601460025 : Int) * (492595043616529292540871564730597318791073033440222620259253413130444097789018915959838236457818591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1648612525292466483271503593219983328271815472256278519138701259446613763596099450934655368725201546340707942466188324775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH1) = N3.frac (-1648612525292466483271503593219983328271815472256278519138701259446613763596099450934655368725201546340707942466188324775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1648612525292466483271503593219983328271815472256278519138701259446613763596099450934655368725201546340707942466188324775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH1)) = N3.frac (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F03AtanDown ^ 2)) * q11EdgeS004G036082F03AtanH1)) = q11EdgeS004G036082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F03AtanDown ^ 2) 0 5 q11EdgeS004G036082F03AtanH1 q11EdgeS004G036082F03AtanH0 q11EdgeS004G036082F03AtanH1_exact hBridge33
theorem q11EdgeS004G036082F03AtanP0_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_984cdc6f8d4ee258 : q11EdgeS004G036082F03AtanP1 = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP1_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP1 = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_984cdc6f8d4ee258
  have hBridge2 : q11EdgeS004G036082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP0 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3346790729335601460025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3346790729335601460025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP0 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 0 q11EdgeS004G036082F03AtanP0 q11EdgeS004G036082F03AtanP1 q11EdgeS004G036082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_682946305ba41c7e : q11EdgeS004G036082F03AtanP2 = N3.frac (11201008185966727151213696556420911673000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP2_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP2 = N3.frac (11201008185966727151213696556420911673000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_682946305ba41c7e
  have hBridge2 : q11EdgeS004G036082F03AtanP1 = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_984cdc6f8d4ee258
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3346790729335601460025 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11201008185966727151213696556420911673000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP1 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (11201008185966727151213696556420911673000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11201008185966727151213696556420911673000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11201008185966727151213696556420911673000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP1 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 1 q11EdgeS004G036082F03AtanP1 q11EdgeS004G036082F03AtanP2 q11EdgeS004G036082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_753cdc19763013ac : q11EdgeS004G036082F03AtanP3 = N3.frac (37487430356005625033116991080866858124038544107106200122737515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP3_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP3 = N3.frac (37487430356005625033116991080866858124038544107106200122737515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_753cdc19763013ac
  have hBridge2 : q11EdgeS004G036082F03AtanP2 = N3.frac (11201008185966727151213696556420911673000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_682946305ba41c7e
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11201008185966727151213696556420911673000625 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (37487430356005625033116991080866858124038544107106200122737515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP2 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (37487430356005625033116991080866858124038544107106200122737515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37487430356005625033116991080866858124038544107106200122737515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (37487430356005625033116991080866858124038544107106200122737515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP2 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 2 q11EdgeS004G036082F03AtanP2 q11EdgeS004G036082F03AtanP3 q11EdgeS004G036082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b182dd4c90d8923 : q11EdgeS004G036082F03AtanP4 = N3.frac (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP4_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP4 = N3.frac (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b182dd4c90d8923
  have hBridge2 : q11EdgeS004G036082F03AtanP3 = N3.frac (37487430356005625033116991080866858124038544107106200122737515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_753cdc19763013ac
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37487430356005625033116991080866858124038544107106200122737515625 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP3 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP3 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 3 q11EdgeS004G036082F03AtanP3 q11EdgeS004G036082F03AtanP4 q11EdgeS004G036082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d1658fcc93059d7 : q11EdgeS004G036082F03AtanP5 = N3.frac (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP5_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP5 = N3.frac (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d1658fcc93059d7
  have hBridge2 : q11EdgeS004G036082F03AtanP4 = N3.frac (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6b182dd4c90d8923
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125462584382093631692747257010047641236264351885382481540916780133163185068591250390625 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP4 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP4 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 4 q11EdgeS004G036082F03AtanP4 q11EdgeS004G036082F03AtanP5 q11EdgeS004G036082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0d906223b2c172b : q11EdgeS004G036082F03AtanP6 = N3.frac (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanP6_exact : (q11EdgeS004G036082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G036082F03AtanP6 = N3.frac (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0d906223b2c172b
  have hBridge2 : q11EdgeS004G036082F03AtanP5 = N3.frac (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d1658fcc93059d7
  have hBridge3 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-57851453995 : Int) * (-57851453995 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3346790729335601460025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F03AtanDown ^ 2) = (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanDown) := pow_two q11EdgeS004G036082F03AtanDown
  have hBridge10 : (q11EdgeS004G036082F03AtanDown ^ 2) = N3.frac (3346790729335601460025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (419897014288476586656367481563748297193733535976889472309748636170891216421383904728459881916659101572265625 : Int) * (3346790729335601460025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F03AtanP5 * (q11EdgeS004G036082F03AtanDown ^ 2)) = N3.frac (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F03AtanP5 * (q11EdgeS004G036082F03AtanDown ^ 2)) = q11EdgeS004G036082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F03AtanDown ^ 2) 5 q11EdgeS004G036082F03AtanP5 q11EdgeS004G036082F03AtanP6 q11EdgeS004G036082F03AtanP5_exact hBridge19
def q11EdgeS004G036082F03AtanSeries : QI := ⟨((-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455 : Rat) / (9009 * 2 ^ 520)), ((-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS004G036082F03AtanShifted : QI := ⟨((2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082F03AtanPositive : QI := ⟨((20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G036082F03AtanValue : QI := ⟨((757775047339 : Rat) / 549755813888), ((189443761835 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_13c33eaa7b0f5d26 : q11EdgeS004G036082F03AtanSeries.lo = N3.frac (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa00929e4bb17444 : q11EdgeS004G036082F03AtanSeries.hi = N3.frac (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanSeries_exact : atser q11EdgeS004G036082F03AtanRatio = q11EdgeS004G036082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082F03AtanRatio q11EdgeS004G036082F03AtanDown q11EdgeS004G036082F03AtanUp q11EdgeS004G036082F03AtanH0 q11EdgeS004G036082F03AtanP6 q11EdgeS004G036082F03AtanSeries
    q11EdgeS004G036082F03AtanDown_exact q11EdgeS004G036082F03AtanUp_exact q11EdgeS004G036082F03AtanH0_exact q11EdgeS004G036082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03AtanDown = N3.frac (-57851453995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F03AtanUp = N3.frac (-28925726997) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082F03AtanH0 = N3.frac (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05447e0a4bb3cc63
  have hBridge7 : q11EdgeS004G036082F03AtanP6 = N3.frac (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b0d906223b2c172b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-57851453995 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57851453994 rfl
  have hBridge11 : q11EdgeS004G036082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-57851453995 : Int) * (1787850552988935186148280482604867245582214298958395615872508232823222188294074848427409574454410315638740190234647824584793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-103429754016174693665494009587771875220881837506422800390658101816431387393757898624884883093571845600028007155117276878993982216098035 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) = N3.frac (-103429754016174693665494009587771875220881837506422800390658101816431387393757898624884883093571845600028007155117276878993982216098035) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082F03AtanDown) = N3.frac (57851453995) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-57851453995) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (57851453995 : Int) * (1405307434696372022810446825129536583313250313753666229138618923422336234126323827331493489305016069336397807133247741797119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) = N3.frac (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat)) = N3.frac (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-103429754016174693665494009587771875220881837506422800390658101816431387393757898624884883093571845600028007155117276878993982216098035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) - (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat))) = N3.frac (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-103429754016174693665494009587771875220881837506422800390658101816431387393757898624884883093571845600028007155117276878993982216098035 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (81299078407168632871023655109375195565215985200039537617597941126203712603980571915340219211171161657950347918387964569513676587401123046875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1625505701905065120449262791911393333210476642696040615922502644072556586633280846224986127766986846357647711172309373626042819210308404284444998757630096049705 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) + (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat))) = N3.frac (-1625505701905065120449262791911393333210476642696040615922502644072556586633280846224986127766986846357647711172309373626042819210308404284444998757630096049705) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-28925726997 : Int) * 1099511627776 - (-57851453995 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G036082F03AtanUp - q11EdgeS004G036082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-1625505701905065120449262791911393333210476642696040615922502644072556586633280846224986127766986846357647711172309373626042819210308404284444998757630096049705 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) + (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F03AtanUp - q11EdgeS004G036082F03AtanDown)) = N3.frac (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082F03AtanSeries.lo = N3.frac (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c33eaa7b0f5d26
  have hBridge53 : q11EdgeS004G036082F03AtanSeries.hi = N3.frac (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa00929e4bb17444
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) - (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat))) = q11EdgeS004G036082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082F03AtanDown * q11EdgeS004G036082F03AtanH0) + (((-q11EdgeS004G036082F03AtanDown) * q11EdgeS004G036082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F03AtanUp - q11EdgeS004G036082F03AtanDown)) = q11EdgeS004G036082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_7bf1ca749641f4f5 : q11EdgeS004G036082F03AtanShifted.lo = N3.frac (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e2d7a04b951ae09 : q11EdgeS004G036082F03AtanShifted.hi = N3.frac (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanShifted_exact : atanS q11EdgeS004G036082F03AtanReduced = q11EdgeS004G036082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082F03AtanReduced q11EdgeS004G036082F03AtanRatio q11EdgeS004G036082F03AtanIndex q11EdgeS004G036082F03AtanSeries q11EdgeS004G036082F03AtanShifted
    q11EdgeS004G036082F03AtanIndex_exact q11EdgeS004G036082F03AtanRatio_exact q11EdgeS004G036082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082F03AtanSeries.lo = N3.frac (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13c33eaa7b0f5d26
  have hBridge9 : q11EdgeS004G036082F03AtanSeries.hi = N3.frac (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa00929e4bb17444
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1625505701905065233129785464247118492449262624290061669311858131327355724624027247143331796884059521019191537855539431545225034096027297630400748895586639018455 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G036082F03AtanSeries.lo) = N3.frac (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-1625505701876941287759466017898876523767270007447551495255233918974466441584015872229958859295323008675148712004130492803570066944643313471550290595305727854121 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G036082F03AtanSeries.hi) = N3.frac (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082F03AtanShifted.lo = N3.frac (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bf1ca749641f4f5
  have hBridge21 : q11EdgeS004G036082F03AtanShifted.hi = N3.frac (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e2d7a04b951ae09
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G036082F03AtanSeries.lo) = q11EdgeS004G036082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G036082F03AtanSeries.hi) = q11EdgeS004G036082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_12379223dfd5e750 : q11EdgeS004G036082F03AtanPositive.lo = N3.frac (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05998eff0f3ca897 : q11EdgeS004G036082F03AtanPositive.hi = N3.frac (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F03AtanPositive_exact : atanP q11EdgeS004G036082F03AtanMagnitude = q11EdgeS004G036082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082F03AtanMagnitude q11EdgeS004G036082F03AtanReduced q11EdgeS004G036082F03AtanShifted q11EdgeS004G036082F03AtanPositive
    q11EdgeS004G036082F03AtanReduced_exact q11EdgeS004G036082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03AtanMagnitude = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (34063694881879359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27427346444379358 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082F03AtanShifted.lo = N3.frac (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7bf1ca749641f4f5
  have hBridge24 : q11EdgeS004G036082F03AtanShifted.hi = N3.frac (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e2d7a04b951ae09
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2837105926886523180125377662849589500737485278749690335859205959404107049171249919308420188474601447216972857280847699484859982252688087485567283636895807686768735771991129283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F03AtanShifted.hi) = N3.frac (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2837105926873112637908044628110877842448403437690275259817505331613713066535157687454374560819588364847352073639925161286653352680434938830197100507503966557255243463911097149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F03AtanShifted.lo) = N3.frac (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082F03AtanPositive.lo = N3.frac (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12379223dfd5e750
  have hBridge46 : q11EdgeS004G036082F03AtanPositive.hi = N3.frac (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05998eff0f3ca897
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F03AtanShifted.hi) = q11EdgeS004G036082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F03AtanShifted.lo) = q11EdgeS004G036082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082F03AtanValue_exact : atanI q11EdgeS004G036082F03AtanArgument = q11EdgeS004G036082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082F03AtanArgument q11EdgeS004G036082F03AtanMagnitude q11EdgeS004G036082F03AtanPositive q11EdgeS004G036082F03AtanValue
    q11EdgeS004G036082F03AtanMagnitude_exact q11EdgeS004G036082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03AtanArgument = N3.frac (34063694881879359) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (34063694881879359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34063694881879359 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F03AtanPositive.lo = N3.frac (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12379223dfd5e750
  have hBridge10 : q11EdgeS004G036082F03AtanPositive.hi = N3.frac (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05998eff0f3ca897
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1515550094678 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6674153834573766981862434710673829957685319785931771413846394811913703769819109356021739283950936818527550399872000609000261757063910252845333980917666217672957197164899991552 rfl
  have hInt13 : (20324267051573973749847590965015808956191947535182236222028576367268510105013451733300185759225285904269703968717005394925369233207044007921536488341719136456716183960154882877 : Int) * 1099511627776 < ((1515550094678 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8070834158694404071611978278686090423474544310469213930381091155675330916085747176449950846931098457358618668780593730860757375047030500163384371608677974327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G036082F03AtanPositive.lo) = N3.frac (1515550094678) 1099511627776 := root129_rdn_cert (1515550094678 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1515550094680 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6674213025105638065526144393330850639731859411690064864280032724099332284744848866027953563274291737732738655982390641916740195290311734077348789432843814813317128443444330495 rfl
  have hInt17 : (20324267051587384292138648939720861469748401441188450899976076315540909014370681394992176560309823269301683203012338109503006708122560128276211767131665681351273268030866635971 : Int) * 1099511627776 ≤ (1515550094680 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8070774968162532987948268596029069741428004684710920479947453243489702401160007666443736567607743538153430412670203697944278936820629018931369563093500377186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G036082F03AtanPositive.hi) = N3.frac (1515550094680) 1099511627776 := root129_rup_cert (1515550094680 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082F03AtanValue.lo = N3.frac (757775047339) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G036082F03AtanValue.hi = N3.frac (189443761835) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1515550094678 : Int) * 549755813888 = (757775047339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082F03AtanPositive.lo) = q11EdgeS004G036082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1515550094680 : Int) * 137438953472 = (189443761835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082F03AtanPositive.hi) = q11EdgeS004G036082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082F03 : EV := ⟨⟨((5386341194443 : Rat) / 1099511627776), ((5386341194451 : Rat) / 1099511627776)⟩, ⟨((1836747281371 : Rat) / 1099511627776), ((459186820343 : Rat) / 274877906944)⟩, ⟨((757775047339 : Rat) / 549755813888), ((189443761835 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G036082F03AtU_exact : edge q11EdgeS004G036082F03U q11EdgeS004G036082Y = q11EdgeS004G036082F03 := by
  refine q11Edge082_exact q11EdgeS004G036082F03U q11EdgeS004G036082Y q11EdgeS004G036082F03LogArgument q11EdgeS004G036082F03AtanArgument q11EdgeS004G036082F03LogValue q11EdgeS004G036082F03AtanValue q11EdgeS004G036082F03
    q11EdgeS004G036082F03LogArgument_exact q11EdgeS004G036082F03AtanArgument_exact q11EdgeS004G036082F03LogValue_exact q11EdgeS004G036082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F03U = N3.frac (34063694881879359) (6529606572111250) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (6529606572111250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6529606572111249 rfl
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (34063694881879359 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34063694881879359 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082F03LogValue.lo = N3.frac (1836747281371) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G036082F03LogValue.hi = N3.frac (459186820343) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1836747281371 : Int) * (1099511627776 : Int) = (1836747281371 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) = N3.frac (1836747281371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (459186820343 : Int) * (274877906944 : Int) = (459186820343 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) = N3.frac (459186820343) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082F03AtanValue.lo = N3.frac (757775047339) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G036082F03AtanValue.hi = N3.frac (189443761835) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1836747281371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (737235653595 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) - (1 : Rat)) = N3.frac (737235653595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34063694881879359 : Int) * (737235653595 : Int) * (1435875670167781602492416000 : Int) = (5022594072020597110860929121 : Int) * 6529606572111250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) - (1 : Rat))) = N3.frac (5022594072020597110860929121) (1435875670167781602492416000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (757775047339 : Int) * (179484458770972700311552 : Int) = (251442962569233059140625 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.lo) = N3.frac (251442962569233059140625) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1435875670167781602492416000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((5022594072020597110860929121 : Int) * 179484458770972700311552 + (251442962569233059140625 : Int) * 1435875670167781602492416000) * (1435875670167781602492416000 : Int) = (7034137772574461583985929121 : Int) * 1435875670167781602492416000 * 179484458770972700311552 := rfl
  have hBridge57 : ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.lo)) = N3.frac (7034137772574461583985929121) (1435875670167781602492416000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((459186820343 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (184308913399 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) - (1 : Rat)) = N3.frac (184308913399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1794844587709727003115520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34063694881879359 : Int) * (184308913399 : Int) * (1794844587709727003115520000 : Int) = (6278242590034262312296631241 : Int) * 6529606572111250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) - (1 : Rat))) = N3.frac (6278242590034262312296631241) (1794844587709727003115520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (44871114692743175077888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (189443761835 : Int) * (44871114692743175077888 : Int) = (62860740642391219140625 : Int) * 5223685257689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.hi) = N3.frac (62860740642391219140625) (44871114692743175077888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1794844587709727003115520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (44871114692743175077888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1794844587709727003115520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6278242590034262312296631241 : Int) * 44871114692743175077888 + (62860740642391219140625 : Int) * 1794844587709727003115520000) * (1794844587709727003115520000 : Int) = (8792672215729911077921631241 : Int) * 1794844587709727003115520000 * 44871114692743175077888 := rfl
  have hBridge77 : ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.hi)) = N3.frac (8792672215729911077921631241) (1794844587709727003115520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1435875670167781602492416000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5386341194443 : Int) * 1435875670167781602492416000 ≤ (7034137772574461583985929121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 821287390587638821626576896 rfl
  have hInt80 : (7034137772574461583985929121 : Int) * 1099511627776 < ((5386341194443 : Int)+1) * 1435875670167781602492416000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 614588279580142780865839103 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.lo))) = N3.frac (5386341194443) 1099511627776 := root129_rdn_cert (5386341194443 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1794844587709727003115520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5386341194451 : Int)-1) * 1794844587709727003115520000 < (8792672215729911077921631241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474425412678672620260950015 rfl
  have hInt84 : (8792672215729911077921631241 : Int) * 1099511627776 ≤ (5386341194451 : Int) * 1794844587709727003115520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 320419175031054382854569984 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.hi))) = N3.frac (5386341194451) 1099511627776 := root129_rup_cert (5386341194451 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082F03.g.lo = N3.frac (5386341194443) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5386341194443 : Int) * 1099511627776 = (5386341194443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.lo))) = q11EdgeS004G036082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082F03.g.hi = N3.frac (5386341194451) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5386341194451 : Int) * 1099511627776 = (5386341194451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F03AtanValue.hi))) = q11EdgeS004G036082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082F03.l.lo = N3.frac (1836747281371) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1836747281371 : Int) * 1099511627776 = (1836747281371 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.lo) = q11EdgeS004G036082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082F03.l.hi = N3.frac (459186820343) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (459186820343 : Int) * 274877906944 = (459186820343 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F03LogValue.hi) = q11EdgeS004G036082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082F03.a.lo = N3.frac (757775047339) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (757775047339 : Int) * 549755813888 = (757775047339 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G036082F03AtanValue.lo = q11EdgeS004G036082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082F03.a.hi = N3.frac (189443761835) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (189443761835 : Int) * 137438953472 = (189443761835 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G036082F03AtanValue.hi = q11EdgeS004G036082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082F03_exact : edge (q11EdgeS004G036082X + frequencyEdge 3) q11EdgeS004G036082Y = q11EdgeS004G036082F03 := by
  rw [q11EdgeS004G036082F03U_exact]
  exact q11EdgeS004G036082F03AtU_exact

end Li2Lean.P0.Q11Data
end
