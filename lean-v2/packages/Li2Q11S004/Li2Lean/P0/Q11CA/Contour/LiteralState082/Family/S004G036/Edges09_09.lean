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
def q11EdgeS004G036082F00U : Rat := ((14474875165545609 : Rat) / 6529606572111250)
def q11EdgeS004G036082F00LogArgument : Rat := ((253563131642037712959348659180881 : Rat) / 42635761986558428646282376562500)
def q11EdgeS004G036082F00AtanArgument : Rat := ((14474875165545609 : Rat) / 6636348437500000)
theorem q11EdgeS004G036082F00U_exact : q11EdgeS004G036082X + frequencyEdge 0 = q11EdgeS004G036082F00U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 2 + (1 : Int) * 3264803286055625) * (6529606572111250 : Int) = (14474875165545609 : Int) * 3264803286055625 * 2 := rfl
  have hBridge7 : (q11EdgeS004G036082X + frequencyEdge 0) = N3.frac (14474875165545609) (6529606572111250) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082F00U = N3.frac (14474875165545609) (6529606572111250) := rfl
  have hInt9 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14474875165545609 : Int) * 6529606572111250 = (14474875165545609 : Int) * 6529606572111250 := rfl
  have hBridge12 : (q11EdgeS004G036082X + frequencyEdge 0) = q11EdgeS004G036082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082F00LogArgument_exact : q11EdgeS004G036082F00U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082F00LogArgument := by
  have hBridge1 : q11EdgeS004G036082F00U = N3.frac (14474875165545609) (6529606572111250) := rfl
  have hInt2 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14474875165545609 : Int) * (14474875165545609 : Int) * (42635761986558428646282376562500 : Int) = (209522011058129021553098659180881 : Int) * 6529606572111250 * 6529606572111250 := rfl
  have hBridge6 : (q11EdgeS004G036082F00U * q11EdgeS004G036082F00U) = N3.frac (209522011058129021553098659180881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00U ^ 2) = (q11EdgeS004G036082F00U * q11EdgeS004G036082F00U) := pow_two q11EdgeS004G036082F00U
  have hBridge8 : (q11EdgeS004G036082F00U ^ 2) = N3.frac (209522011058129021553098659180881) (42635761986558428646282376562500) := hBridge7.trans hBridge6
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
  have hInt20 : ((209522011058129021553098659180881 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 42635761986558428646282376562500) * (42635761986558428646282376562500 : Int) = (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082F00U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082F00LogArgument = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := rfl
  have hInt23 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 = (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 := rfl
  have hBridge26 : ((q11EdgeS004G036082F00U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082F00AtanArgument_exact : q11EdgeS004G036082F00U / q11EdgeS004G036082Y = q11EdgeS004G036082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G036082F00U = N3.frac (14474875165545609) (6529606572111250) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14474875165545609 : Int) * 5223685257689 * (6636348437500000 : Int) = (14474875165545609 : Int) * 6529606572111250 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082F00U / q11EdgeS004G036082Y) = N3.frac (14474875165545609) (6636348437500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082F00AtanArgument = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hInt10 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14474875165545609 : Int) * 6636348437500000 = (14474875165545609 : Int) * 6636348437500000 := rfl
  have hBridge13 : (q11EdgeS004G036082F00U / q11EdgeS004G036082Y) = q11EdgeS004G036082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082F00LogK : Int := 3
def q11EdgeS004G036082F00LogDown : Rat := ((817376067137 : Rat) / 1099511627776)
def q11EdgeS004G036082F00LogUp : Rat := ((408688033569 : Rat) / 549755813888)
def q11EdgeS004G036082F00LogY : Rat := ((-282135560639 : Rat) / 1916887694913)
theorem q11EdgeS004G036082F00LogK_exact : logRed q11EdgeS004G036082F00LogArgument = q11EdgeS004G036082F00LogK := by
  have hBridge1 : q11EdgeS004G036082F00LogArgument = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := rfl
  have hInt2 : (42635761986558428646282376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5707048165904702621926934419021 : Int) * 253563131642037712959348659180881 + (-33940920437518234117587896140071 : Int) * 42635761986558428646282376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082F00LogArgument.num = (253563131642037712959348659180881 : Int) ∧ q11EdgeS004G036082F00LogArgument.den = (42635761986558428646282376562500 : Nat) := N3.canonical hInt2 (5707048165904702621926934419021) (-33940920437518234117587896140071) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 253563131642037712959348659180881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (253563131642037712959348659180881 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 253563131642037712959348659180881 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 105 ≤ 42635761986558428646282376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42635761986558428646282376562500 : Nat) < 2 ^ (105 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42635761986558428646282376562500 = 105 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (253563131642037712959348659180881 : Int) * 1 * (170543047946233714585129506250000 : Int) = (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082F00LogArgument / pow2z (2 : Int)) = N3.frac (253563131642037712959348659180881) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt41 : (4 : Int) * 170543047946233714585129506250000 < (253563131642037712959348659180881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78517203141178280537527952542642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082F00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (107 : Int) - 105 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G036082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082F00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 253563131642037712959348659180881 : Int) - (Nat.log2 42635761986558428646282376562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082F00LogArgument (2) he hBridge42
theorem q11EdgeS004G036082F00LogDown_exact : rdn (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK) = q11EdgeS004G036082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogArgument = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253563131642037712959348659180881 : Int) * 1 * (341086095892467429170259012500000 : Int) = (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK) = N3.frac (253563131642037712959348659180881) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (341086095892467429170259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817376067137 : Int) * 341086095892467429170259012500000 ≤ (253563131642037712959348659180881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18380207458271567814192915250656 rfl
  have hInt18 : (253563131642037712959348659180881 : Int) * 1099511627776 < ((817376067137 : Int)+1) * 341086095892467429170259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322705888434195861356066097249343 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK)) = N3.frac (817376067137) 1099511627776 := root129_rdn_cert (817376067137 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F00LogDown = N3.frac (817376067137) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817376067137 : Int) * 1099511627776 = (817376067137 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK)) = q11EdgeS004G036082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F00LogUp_exact : rup (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK) = q11EdgeS004G036082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G036082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G036082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogArgument = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := rfl
  have hInt10 : (42635761986558428646282376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (253563131642037712959348659180881 : Int) * 1 * (341086095892467429170259012500000 : Int) = (253563131642037712959348659180881 : Int) * 42635761986558428646282376562500 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK) = N3.frac (253563131642037712959348659180881) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (341086095892467429170259012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817376067138 : Int)-1) * 341086095892467429170259012500000 < (253563131642037712959348659180881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18380207458271567814192915250655 rfl
  have hInt18 : (253563131642037712959348659180881 : Int) * 1099511627776 ≤ (817376067138 : Int) * 341086095892467429170259012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322705888434195861356066097249344 rfl
  have hBridge19 : (rup (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK)) = N3.frac (817376067138) 1099511627776 := root129_rup_cert (817376067138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082F00LogUp = N3.frac (408688033569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817376067138 : Int) * 549755813888 = (408688033569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082F00LogArgument / pow2z q11EdgeS004G036082F00LogK)) = q11EdgeS004G036082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082F00LogY_exact : logCoordinate q11EdgeS004G036082F00LogDown = q11EdgeS004G036082F00LogY := by
  have hBridge1 : q11EdgeS004G036082F00LogDown = N3.frac (817376067137) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817376067137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282135560639 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082F00LogDown - (1 : Rat)) = N3.frac (-282135560639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817376067137 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916887694913 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082F00LogDown + (1 : Rat)) = N3.frac (1916887694913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282135560639 : Int) * 1099511627776 * (1916887694913 : Int) = (-282135560639 : Int) * 1099511627776 * (1916887694913 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082F00LogDown - (1 : Rat)) / (q11EdgeS004G036082F00LogDown + (1 : Rat))) = N3.frac (-282135560639) (1916887694913) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082F00LogDown = ((q11EdgeS004G036082F00LogDown - (1 : Rat)) / (q11EdgeS004G036082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082F00LogDown = N3.frac (-282135560639) (1916887694913) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt23 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282135560639 : Int) * 1916887694913 = (-282135560639 : Int) * 1916887694913 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082F00LogDown = q11EdgeS004G036082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082F00LogH0 : Rat := ((259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148 : Rat) / 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865)
def q11EdgeS004G036082F00LogH1 : Rat := ((23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923 : Rat) / 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585)
def q11EdgeS004G036082F00LogH2 : Rat := ((3880189077317095882885982393243745476918606857622103717831334397152947663968 : Rat) / 19100324544567503141337052815404502371068805522468734661722718054507294238465)
def q11EdgeS004G036082F00LogH3 : Rat := ((151064849105573389650510389339291778101219140953655 : Rat) / 1039626648820219150950465390599536763058811621131597)
def q11EdgeS004G036082F00LogH4 : Rat := ((4570605228354596204627572 : Rat) / 40419042783997620226853259)
def q11EdgeS004G036082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F00LogP1 : Rat := ((79600474577082846088321 : Rat) / 3674458434908874566077569)
def q11EdgeS004G036082F00LogP2 : Rat := ((6336235552896812504823406177704784090932599041 : Rat) / 13501644789872975986369680397396581338426124949761)
def q11EdgeS004G036082F00LogP3 : Rat := ((504367357042771194824769182919108387388260593747516718452408765900161 : Rat) / 49611232583292215951524812507544162002776118240178531588890176764954011009)
def q11EdgeS004G036082F00LogP4 : Rat := ((40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681 : Rat) / 182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121)
def q11EdgeS004G036082F00LogP5 : Rat := ((3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601 : Rat) / 669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849)
def q11EdgeS004G036082F00LogP6 : Rat := ((254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921 : Rat) / 2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081)
theorem q11EdgeS004G036082F00LogH6_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 6 0 = q11EdgeS004G036082F00LogH6 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082F00LogH5_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 5 1 = q11EdgeS004G036082F00LogH5 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3674458434908874566077569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH6)) = q11EdgeS004G036082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 5 0 q11EdgeS004G036082F00LogH6 q11EdgeS004G036082F00LogH5 q11EdgeS004G036082F00LogH6_exact hBridge32
theorem q11EdgeS004G036082F00LogH4_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 4 2 = q11EdgeS004G036082F00LogH4 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH4 = N3.frac (4570605228354596204627572) (40419042783997620226853259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (1 : Int) * (40419042783997620226853259 : Int) = (79600474577082846088321 : Int) * 3674458434908874566077569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH5) = N3.frac (79600474577082846088321) (40419042783997620226853259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40419042783997620226853259 + (79600474577082846088321 : Int) * 9) * (40419042783997620226853259 : Int) = (4570605228354596204627572 : Int) * 9 * 40419042783997620226853259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH5)) = N3.frac (4570605228354596204627572) (40419042783997620226853259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4570605228354596204627572 : Int) * 40419042783997620226853259 = (4570605228354596204627572 : Int) * 40419042783997620226853259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH5)) = q11EdgeS004G036082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 4 1 q11EdgeS004G036082F00LogH5 q11EdgeS004G036082F00LogH4 q11EdgeS004G036082F00LogH5_exact hBridge32
theorem q11EdgeS004G036082F00LogH3_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 3 3 = q11EdgeS004G036082F00LogH3 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH3 = N3.frac (151064849105573389650510389339291778101219140953655) (1039626648820219150950465390599536763058811621131597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH4 = N3.frac (4570605228354596204627572) (40419042783997620226853259) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40419042783997620226853259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148518092688602735850066484371362394722687374447371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (4570605228354596204627572 : Int) * (148518092688602735850066484371362394722687374447371 : Int) = (363822345281521971491986423989911911218823786612 : Int) * 3674458434908874566077569 * 40419042783997620226853259 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH4) = N3.frac (363822345281521971491986423989911911218823786612) (148518092688602735850066484371362394722687374447371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148518092688602735850066484371362394722687374447371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1039626648820219150950465390599536763058811621131597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148518092688602735850066484371362394722687374447371 + (363822345281521971491986423989911911218823786612 : Int) * 7) * (1039626648820219150950465390599536763058811621131597 : Int) = (151064849105573389650510389339291778101219140953655 : Int) * 7 * 148518092688602735850066484371362394722687374447371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH4)) = N3.frac (151064849105573389650510389339291778101219140953655) (1039626648820219150950465390599536763058811621131597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1039626648820219150950465390599536763058811621131597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1039626648820219150950465390599536763058811621131597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151064849105573389650510389339291778101219140953655 : Int) * 1039626648820219150950465390599536763058811621131597 = (151064849105573389650510389339291778101219140953655 : Int) * 1039626648820219150950465390599536763058811621131597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH4)) = q11EdgeS004G036082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 3 2 q11EdgeS004G036082F00LogH4 q11EdgeS004G036082F00LogH3 q11EdgeS004G036082F00LogH4_exact hBridge32
theorem q11EdgeS004G036082F00LogH2_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 2 4 = q11EdgeS004G036082F00LogH2 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH2 = N3.frac (3880189077317095882885982393243745476918606857622103717831334397152947663968) (19100324544567503141337052815404502371068805522468734661722718054507294238465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH3 = N3.frac (151064849105573389650510389339291778101219140953655) (1039626648820219150950465390599536763058811621131597) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1039626648820219150950465390599536763058811621131597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3820064908913500628267410563080900474213761104493746932344543610901458847693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (151064849105573389650510389339291778101219140953655 : Int) * (3820064908913500628267410563080900474213761104493746932344543610901458847693 : Int) = (12024833680719050923714366032569000540969150625671357097358157250297763255 : Int) * 3674458434908874566077569 * 1039626648820219150950465390599536763058811621131597 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH3) = N3.frac (12024833680719050923714366032569000540969150625671357097358157250297763255) (3820064908913500628267410563080900474213761104493746932344543610901458847693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3820064908913500628267410563080900474213761104493746932344543610901458847693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19100324544567503141337052815404502371068805522468734661722718054507294238465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3820064908913500628267410563080900474213761104493746932344543610901458847693 + (12024833680719050923714366032569000540969150625671357097358157250297763255 : Int) * 5) * (19100324544567503141337052815404502371068805522468734661722718054507294238465 : Int) = (3880189077317095882885982393243745476918606857622103717831334397152947663968 : Int) * 5 * 3820064908913500628267410563080900474213761104493746932344543610901458847693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH3)) = N3.frac (3880189077317095882885982393243745476918606857622103717831334397152947663968) (19100324544567503141337052815404502371068805522468734661722718054507294238465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19100324544567503141337052815404502371068805522468734661722718054507294238465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19100324544567503141337052815404502371068805522468734661722718054507294238465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3880189077317095882885982393243745476918606857622103717831334397152947663968 : Int) * 19100324544567503141337052815404502371068805522468734661722718054507294238465 = (3880189077317095882885982393243745476918606857622103717831334397152947663968 : Int) * 19100324544567503141337052815404502371068805522468734661722718054507294238465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH3)) = q11EdgeS004G036082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 2 3 q11EdgeS004G036082F00LogH3 q11EdgeS004G036082F00LogH2 q11EdgeS004G036082F00LogH3_exact hBridge32
theorem q11EdgeS004G036082F00LogH1_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 1 5 = q11EdgeS004G036082F00LogH1 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH1 = N3.frac (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923) (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH2 = N3.frac (3880189077317095882885982393243745476918606857622103717831334397152947663968) (19100324544567503141337052815404502371068805522468734661722718054507294238465) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19100324544567503141337052815404502371068805522468734661722718054507294238465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (3880189077317095882885982393243745476918606857622103717831334397152947663968 : Int) * (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) = (308864892003254036680138602506305175969441827759867768835145152331208108898344141334650583557317728 : Int) * 3674458434908874566077569 * 19100324544567503141337052815404502371068805522468734661722718054507294238465 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH2) = N3.frac (308864892003254036680138602506305175969441827759867768835145152331208108898344141334650583557317728) (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 + (308864892003254036680138602506305175969441827759867768835145152331208108898344141334650583557317728 : Int) * 3) * (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) = (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923 : Int) * 3 * 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH2)) = N3.frac (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923) (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923 : Int) * 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 = (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923 : Int) * 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH2)) = q11EdgeS004G036082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 1 4 q11EdgeS004G036082F00LogH2 q11EdgeS004G036082F00LogH1 q11EdgeS004G036082F00LogH2_exact hBridge32
theorem q11EdgeS004G036082F00LogH0_exact : hsum (q11EdgeS004G036082F00LogY ^ 2) 0 6 = q11EdgeS004G036082F00LogH0 := by
  have hBridge1 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt2 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge6 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge8 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082F00LogH0 = N3.frac (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148) (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082F00LogH1 = N3.frac (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923) (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585) := rfl
  have hInt19 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79600474577082846088321 : Int) * (23703314436097610697477457903889780525115104862136621768458074807198930939616069933134401812881814923 : Int) * (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) = (1886795078163188678296271002875586475988946826864028242716911511276600927717950524532359253877912985100834221925645633814283 : Int) * 3674458434908874566077569 * 70183348632283069982391957904150426047436989103130261998868788964603168492153177375399253687973491585 := rfl
  have hBridge23 : ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH1) = N3.frac (1886795078163188678296271002875586475988946826864028242716911511276600927717950524532359253877912985100834221925645633814283) (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 + (1886795078163188678296271002875586475988946826864028242716911511276600927717950524532359253877912985100834221925645633814283 : Int) * 1) * (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) = (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148 : Int) * 1 * 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH1)) = N3.frac (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148) (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148 : Int) * 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 = (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148 : Int) * 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082F00LogY ^ 2) * q11EdgeS004G036082F00LogH1)) = q11EdgeS004G036082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 0 5 q11EdgeS004G036082F00LogH1 q11EdgeS004G036082F00LogH0 q11EdgeS004G036082F00LogH1_exact hBridge32
theorem q11EdgeS004G036082F00LogP0_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F00LogP0 := by
  have hBridge1 : q11EdgeS004G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082F00LogP1_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F00LogP1 := by
  have hBridge1 : q11EdgeS004G036082F00LogP1 = N3.frac (79600474577082846088321) (3674458434908874566077569) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79600474577082846088321 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP0 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79600474577082846088321 : Int) * 3674458434908874566077569 = (79600474577082846088321 : Int) * 3674458434908874566077569 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP0 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 0 q11EdgeS004G036082F00LogP0 q11EdgeS004G036082F00LogP1 q11EdgeS004G036082F00LogP0_exact hBridge19
theorem q11EdgeS004G036082F00LogP2_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F00LogP2 := by
  have hBridge1 : q11EdgeS004G036082F00LogP2 = N3.frac (6336235552896812504823406177704784090932599041) (13501644789872975986369680397396581338426124949761) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP1 = N3.frac (79600474577082846088321) (3674458434908874566077569) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13501644789872975986369680397396581338426124949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79600474577082846088321 : Int) * (79600474577082846088321 : Int) * (13501644789872975986369680397396581338426124949761 : Int) = (6336235552896812504823406177704784090932599041 : Int) * 3674458434908874566077569 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP1 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (6336235552896812504823406177704784090932599041) (13501644789872975986369680397396581338426124949761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13501644789872975986369680397396581338426124949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13501644789872975986369680397396581338426124949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6336235552896812504823406177704784090932599041 : Int) * 13501644789872975986369680397396581338426124949761 = (6336235552896812504823406177704784090932599041 : Int) * 13501644789872975986369680397396581338426124949761 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP1 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 1 q11EdgeS004G036082F00LogP1 q11EdgeS004G036082F00LogP2 q11EdgeS004G036082F00LogP1_exact hBridge19
theorem q11EdgeS004G036082F00LogP3_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F00LogP3 := by
  have hBridge1 : q11EdgeS004G036082F00LogP3 = N3.frac (504367357042771194824769182919108387388260593747516718452408765900161) (49611232583292215951524812507544162002776118240178531588890176764954011009) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP2 = N3.frac (6336235552896812504823406177704784090932599041) (13501644789872975986369680397396581338426124949761) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (13501644789872975986369680397396581338426124949761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49611232583292215951524812507544162002776118240178531588890176764954011009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6336235552896812504823406177704784090932599041 : Int) * (79600474577082846088321 : Int) * (49611232583292215951524812507544162002776118240178531588890176764954011009 : Int) = (504367357042771194824769182919108387388260593747516718452408765900161 : Int) * 13501644789872975986369680397396581338426124949761 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP2 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (504367357042771194824769182919108387388260593747516718452408765900161) (49611232583292215951524812507544162002776118240178531588890176764954011009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49611232583292215951524812507544162002776118240178531588890176764954011009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49611232583292215951524812507544162002776118240178531588890176764954011009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (504367357042771194824769182919108387388260593747516718452408765900161 : Int) * 49611232583292215951524812507544162002776118240178531588890176764954011009 = (504367357042771194824769182919108387388260593747516718452408765900161 : Int) * 49611232583292215951524812507544162002776118240178531588890176764954011009 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP2 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 2 q11EdgeS004G036082F00LogP2 q11EdgeS004G036082F00LogP3 q11EdgeS004G036082F00LogP2_exact hBridge19
theorem q11EdgeS004G036082F00LogP4_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F00LogP4 := by
  have hBridge1 : q11EdgeS004G036082F00LogP4 = N3.frac (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681) (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP3 = N3.frac (504367357042771194824769182919108387388260593747516718452408765900161) (49611232583292215951524812507544162002776118240178531588890176764954011009) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (49611232583292215951524812507544162002776118240178531588890176764954011009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504367357042771194824769182919108387388260593747516718452408765900161 : Int) * (79600474577082846088321 : Int) * (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 : Int) = (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681 : Int) * 49611232583292215951524812507544162002776118240178531588890176764954011009 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP3 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681) (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681 : Int) * 182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 = (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681 : Int) * 182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP3 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 3 q11EdgeS004G036082F00LogP3 q11EdgeS004G036082F00LogP4 q11EdgeS004G036082F00LogP3_exact hBridge19
theorem q11EdgeS004G036082F00LogP5_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F00LogP5 := by
  have hBridge1 : q11EdgeS004G036082F00LogP5 = N3.frac (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601) (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP4 = N3.frac (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681) (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40147880981793575257884748078626597363653260278910269423721601424879042547761856351274119681 : Int) * (79600474577082846088321 : Int) * (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 : Int) = (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601 : Int) * 182294412031904077876342747802988119603732439228909771425633218089878359719878382793244814773957121 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP4 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601) (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601 : Int) * 669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 = (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601 : Int) * 669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP4 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 4 q11EdgeS004G036082F00LogP4 q11EdgeS004G036082F00LogP5 q11EdgeS004G036082F00LogP4_exact hBridge19
theorem q11EdgeS004G036082F00LogP6_exact : (q11EdgeS004G036082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F00LogP6 := by
  have hBridge1 : q11EdgeS004G036082F00LogP6 = N3.frac (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921) (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081) := rfl
  have hBridge2 : q11EdgeS004G036082F00LogP5 = N3.frac (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601) (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849) := rfl
  have hBridge3 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hInt4 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge8 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge10 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge9.trans hBridge8
  have hInt11 : (669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3195790379415007382070909774957571140712457302812129754283457976221122747187380043345575340837648420456973650345601 : Int) * (79600474577082846088321 : Int) * (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 : Int) = (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921 : Int) * 669833239927383770665582810919818650473213710516388364373768846737093803333129487386129009092038041847128387488685565918849 * 3674458434908874566077569 := rfl
  have hBridge15 : (q11EdgeS004G036082F00LogP5 * (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921) (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921 : Int) * 2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 = (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921 : Int) * 2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 := rfl
  have hBridge19 : (q11EdgeS004G036082F00LogP5 * (q11EdgeS004G036082F00LogY ^ 2)) = q11EdgeS004G036082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00LogY ^ 2) 5 q11EdgeS004G036082F00LogP5 q11EdgeS004G036082F00LogP6 q11EdgeS004G036082F00LogP5_exact hBridge19
def q11EdgeS004G036082F00LogPositive : QI := ⟨((1960340664075 : Rat) / 1099511627776), ((1960340664145 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082F00LogPositive_exact : logPos q11EdgeS004G036082F00LogArgument q11EdgeS004G036082F00LogK = q11EdgeS004G036082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082F00LogArgument q11EdgeS004G036082F00LogK q11EdgeS004G036082F00LogDown q11EdgeS004G036082F00LogUp q11EdgeS004G036082F00LogY q11EdgeS004G036082F00LogH0 q11EdgeS004G036082F00LogP6 q11EdgeS004G036082F00LogPositive
    q11EdgeS004G036082F00LogDown_exact q11EdgeS004G036082F00LogUp_exact q11EdgeS004G036082F00LogY_exact q11EdgeS004G036082F00LogH0_exact q11EdgeS004G036082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00LogDown = N3.frac (817376067137) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082F00LogUp = N3.frac (408688033569) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G036082F00LogY = N3.frac (-282135560639) (1916887694913) := rfl
  have hBridge7 : q11EdgeS004G036082F00LogH0 = N3.frac (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148) (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865) := rfl
  have hBridge8 : q11EdgeS004G036082F00LogP6 = N3.frac (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921) (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817376067137 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817376067136 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916887694913 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916887694912 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282135560639 : Int) * 1 < (0 : Int) * 1916887694913 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282135560638 rfl
  have hBridge16 : q11EdgeS004G036082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082F00LogY) = N3.frac (282135560639) (1916887694913) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282135560639) (1916887694913))
  have hInt18 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282135560639 : Int) * (259772592450205940384545653207005766908176225375673548526617917505057715210972803168192027754312559096245263405069588512571148 : Int) * (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) = (-73291086009585311681401999118849040369144452979376475005799918569832110599100209986439253162473222010657976550637538509803294940355843572 : Int) * 1916887694913 * 257885797372042751706249382204130180432187278548809520283901005993781114283254852643659668500434646111144429183143942878756865 := rfl
  have hBridge22 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0) = N3.frac (-73291086009585311681401999118849040369144452979376475005799918569832110599100209986439253162473222010657976550637538509803294940355843572) (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73291086009585311681401999118849040369144452979376475005799918569832110599100209986439253162473222010657976550637538509803294940355843572 : Int) * (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) = (-146582172019170623362803998237698080738288905958752950011599837139664221198200419972878506324946444021315953101275077019606589880711687144 : Int) * 1 * 494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) = N3.frac (-146582172019170623362803998237698080738288905958752950011599837139664221198200419972878506324946444021315953101275077019606589880711687144) (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4717986608161601764494086967435777306768454319804796302602105321584569582167270356026749626821637477313242017726825203237223707437125244574877113880782005061953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282135560639 : Int) * (254386430850310237980831196954658846423051804372446030069639368631130831155452750448505895785192943320061133275857024246502678432619825921 : Int) * (4717986608161601764494086967435777306768454319804796302602105321584569582167270356026749626821637477313242017726825203237223707437125244574877113880782005061953 : Int) = (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 1916887694913 * 2461274398433515238960205643776807278100367039499164939362048892128272457705160478818295397570919863879616612534179707657676493146534126757293198081 := rfl
  have hBridge32 : ((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) = N3.frac (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519) (4717986608161601764494086967435777306768454319804796302602105321584569582167270356026749626821637477313242017726825203237223707437125244574877113880782005061953) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916887694913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282135560639 : Int) * (-282135560639 : Int) * (3674458434908874566077569 : Int) = (79600474577082846088321 : Int) * 1916887694913 * 1916887694913 := rfl
  have hBridge37 : (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) = N3.frac (79600474577082846088321) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082F00LogY ^ 2) = (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogY) := pow_two q11EdgeS004G036082F00LogY
  have hBridge39 : (q11EdgeS004G036082F00LogY ^ 2) = N3.frac (79600474577082846088321) (3674458434908874566077569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3674458434908874566077569 - (79600474577082846088321 : Int) * 1) * (3674458434908874566077569 : Int) = (3594857960331791719989248 : Int) * 1 * 3674458434908874566077569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2)) = N3.frac (3594857960331791719989248) (3674458434908874566077569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4717986608161601764494086967435777306768454319804796302602105321584569582167270356026749626821637477313242017726825203237223707437125244574877113880782005061953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3674458434908874566077569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4615779989224218538604402747274885935522199311255524396545521218791013635715519002456255017840666996248718317060547214877288004272935699034142571034918546046976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3594857960331791719989248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 3674458434908874566077569 * (4615779989224218538604402747274885935522199311255524396545521218791013635715519002456255017840666996248718317060547214877288004272935699034142571034918546046976 : Int) = (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 4717986608161601764494086967435777306768454319804796302602105321584569582167270356026749626821637477313242017726825203237223707437125244574877113880782005061953 * (3594857960331791719989248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))) = N3.frac (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519) (4615779989224218538604402747274885935522199311255524396545521218791013635715519002456255017840666996248718317060547214877288004272935699034142571034918546046976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4615779989224218538604402747274885935522199311255524396545521218791013635715519002456255017840666996248718317060547214877288004272935699034142571034918546046976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * (2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 : Int) = (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 1 * 4615779989224218538604402747274885935522199311255524396545521218791013635715519002456255017840666996248718317060547214877288004272935699034142571034918546046976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2)))) = N3.frac (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519) (2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G036082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408688033569 : Int) * 1099511627776 - (817376067137 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817376067137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817376067137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817376067137 : Int) = (1 : Int) * 1099511627776 * (817376067137 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) / q11EdgeS004G036082F00LogDown) = N3.frac (1) (817376067137) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146582172019170623362803998237698080738288905958752950011599837139664221198200419972878506324946444021315953101275077019606589880711687144 : Int) * 2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 - (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745) * (126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840 : Int) = (-37638720570078825846346882615680733922307504015085786077537589024073556658564945368422450553341845393595915610584110549770999722048535416187355323819538118066953 : Int) * 494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 * 2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) = N3.frac (-37638720570078825846346882615680733922307504015085786077537589024073556658564945368422450553341845393595915610584110549770999722048535416187355323819538118066953) (126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37638720570078825846346882615680733922307504015085786077537589024073556658564945368422450553341845393595915610584110549770999722048535416187355323819538118066953 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840) * (12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000 : Int) = (21582890271494214484120282611100465634468421452410207452556269314976145695521519149467958258518811725379328894718116867638317356420814060191909635942244117051136365050413458759 : Int) * 126933949703666009811621075550059363226860481059526920905001833516752874982176772567547012990618342396839753719165048409125420117505731723438920703460260016291840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogK : Rat) * L2.lo)) = N3.frac (21582890271494214484120282611100465634468421452410207452556269314976145695521519149467958258518811725379328894718116867638317356420814060191909635942244117051136365050413458759) (12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146582172019170623362803998237698080738288905958752950011599837139664221198200419972878506324946444021315953101275077019606589880711687144 : Int) * 2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 + (71771458286906484479803321088024103098548720599960612257467555481290087036601709909663769607252318178391997852537620178993249714602328371767919523519 : Int) * 494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745) * (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) = (-12546240187394655144929056440967456200874950891415142270513973891917375185207678598132087487759610245599386870320330261997287167453092649193699734308355656826621 : Int) * 494338111675296023388281975950005424796830250488150133097316316722900876971501014639026266136263884122594544457297960179138388384824327745 * 2307889994612109269302201373637442967761099655627762198272760609395506817857759501228127508920333498124359158530273607438644002136467849517071285517459273023488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) = N3.frac (-12546240187394655144929056440967456200874950891415142270513973891917375185207678598132087487759610245599386870320330261997287167453092649193699734308355656826621) (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817376067137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12546240187394655144929056440967456200874950891415142270513973891917375185207678598132087487759610245599386870320330261997287167453092649193699734308355656826621 : Int) * 817376067137 + (1 : Int) * 42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280) * (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) = (-12546240187342890335230026078963426707326296401070914348342604008923003631301282263543931964543630114653186595134167007795696607575072756053683783061240431165181 : Int) * 42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 * 817376067137 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) / q11EdgeS004G036082F00LogDown)) = N3.frac (-12546240187342890335230026078963426707326296401070914348342604008923003631301282263543931964543630114653186595134167007795696607575072756053683783061240431165181) (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12546240187342890335230026078963426707326296401070914348342604008923003631301282263543931964543630114653186595134167007795696607575072756053683783061240431165181 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280) * (4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000 : Int) = (7194296757420645691873127645494914702130860423003771401084479807939128749073277432602756858619171797588747298407011212653528587460324844775250708871398916007736537084624106387 : Int) * 42311316567888669937207025183353121075620160353175640301667277838917624994058924189182337663539447465613251239721682803041806705835243907812973567820086672097280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) / q11EdgeS004G036082F00LogDown)) + ((q11EdgeS004G036082F00LogK : Rat) * L2.hi)) = N3.frac (7194296757420645691873127645494914702130860423003771401084479807939128749073277432602756858619171797588747298407011212653528587460324844775250708871398916007736537084624106387) (4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1960340664075 : Int) * 12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000 ≤ (21582890271494214484120282611100465634468421452410207452556269314976145695521519149467958258518811725379328894718116867638317356420814060191909635942244117051136365050413458759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822326006651798698308616468255302550341943566051041446104779258799206944956254978475949176674819707976286379818469832839094847281815086471233111942616967127858341926334889984 rfl
  have hInt115 : (21582890271494214484120282611100465634468421452410207452556269314976145695521519149467958258518811725379328894718116867638317356420814060191909635942244117051136365050413458759 : Int) * 1099511627776 < ((1960340664075 : Int)+1) * 12105364771238900166666133456235824892698333841278736200809653617549216745584180123095227526723703612979865428844933358109037410498212025016681738229776384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11283038764587101468357516987980522342356390275227694754704874358750009800627925144619278350048883905003579049026463525269942563216396938545448626287159416872141658073665110015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogK : Rat) * L2.lo))) = N3.frac (1960340664075) 1099511627776 := root129_rdn_cert (1960340664075 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1960340664145 : Int)-1) * 4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000 < (7194296757420645691873127645494914702130860423003771401084479807939128749073277432602756858619171797588747298407011212653528587460324844775250708871398916007736537084624106387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3224024350250862000381561124196753242136473220001990933014055934965274168229325107401995829008289331674632187468043753782778881327428656210975494186044867264440674659768205311 rfl
  have hInt119 : (7194296757420645691873127645494914702130860423003771401084479807939128749073277432602756858619171797588747298407011212653528587460324844775250708871398916007736537084624106387 : Int) * 1099511627776 ≤ (1960340664145 : Int) * 4035121590412966722222044485411941630899444613759578733603217872516405581861393374365075842241234537659955142948311119369679136832737341672227246076592128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 811097240162104721840483361215188388762971393757587800589161937551131413632068266963080013232945205985322955480267365586900255505308685461251751890547260735559325340231794688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) / q11EdgeS004G036082F00LogDown)) + ((q11EdgeS004G036082F00LogK : Rat) * L2.hi))) = N3.frac (1960340664145) 1099511627776 := root129_rup_cert (1960340664145 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082F00LogPositive.lo = N3.frac (1960340664075) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G036082F00LogPositive.hi = N3.frac (1960340664145) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1960340664075 : Int) * 1099511627776 = (1960340664075 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogK : Rat) * L2.lo))) = q11EdgeS004G036082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1960340664145 : Int) * 1099511627776 = (1960340664145 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082F00LogY * q11EdgeS004G036082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082F00LogY) * q11EdgeS004G036082F00LogP6) / ((1 : Rat) - (q11EdgeS004G036082F00LogY ^ 2))))) + ((q11EdgeS004G036082F00LogUp - q11EdgeS004G036082F00LogDown) / q11EdgeS004G036082F00LogDown)) + ((q11EdgeS004G036082F00LogK : Rat) * L2.hi))) = q11EdgeS004G036082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082F00LogValue : QI := ⟨((1960340664075 : Rat) / 1099511627776), ((1960340664145 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G036082F00LogValue_exact : logI q11EdgeS004G036082F00LogArgument = q11EdgeS004G036082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082F00LogArgument q11EdgeS004G036082F00LogK q11EdgeS004G036082F00LogPositive q11EdgeS004G036082F00LogValue q11EdgeS004G036082F00LogK_exact q11EdgeS004G036082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00LogArgument = N3.frac (253563131642037712959348659180881) (42635761986558428646282376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42635761986558428646282376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42635761986558428646282376562499 rfl
  have hInt7 : (0 : Int) * 42635761986558428646282376562500 < (253563131642037712959348659180881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 253563131642037712959348659180880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F00LogPositive.lo = N3.frac (1960340664075) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G036082F00LogPositive.hi = N3.frac (1960340664145) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G036082F00LogValue.lo = N3.frac (1960340664075) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G036082F00LogValue.hi = N3.frac (1960340664145) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1960340664075 : Int) * 1099511627776 = (1960340664075 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G036082F00LogPositive.lo = q11EdgeS004G036082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1960340664145 : Int) * 1099511627776 = (1960340664145 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G036082F00LogPositive.hi = q11EdgeS004G036082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082F00AtanMagnitude : Rat := ((14474875165545609 : Rat) / 6636348437500000)
def q11EdgeS004G036082F00AtanReduced : Rat := ((6636348437500000 : Rat) / 14474875165545609)
def q11EdgeS004G036082F00AtanRatio : Rat := ((-1202178290545609 : Rat) / 35586098768591218)
def q11EdgeS004G036082F00AtanDown : Rat := ((-9285992669 : Rat) / 274877906944)
def q11EdgeS004G036082F00AtanUp : Rat := ((-37143970675 : Rat) / 1099511627776)
def q11EdgeS004G036082F00AtanIndex : Nat := 2
theorem q11EdgeS004G036082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082F00AtanArgument = q11EdgeS004G036082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082F00AtanArgument = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (0 : Int) * 6636348437500000 ≤ (14474875165545609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14474875165545609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082F00AtanMagnitude = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14474875165545609 : Int) * 6636348437500000 = (14474875165545609 : Int) * 6636348437500000 := rfl
  have hBridge11 : q11EdgeS004G036082F00AtanArgument = q11EdgeS004G036082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082F00AtanMagnitude = q11EdgeS004G036082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G036082F00AtanMagnitude = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt5 : (1 : Int) * 6636348437500000 < (14474875165545609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7838526728045608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6636348437500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6636348437500000 * (14474875165545609 : Int) = (6636348437500000 : Int) * 1 * (14474875165545609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082F00AtanMagnitude) = N3.frac (6636348437500000) (14474875165545609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082F00AtanReduced = N3.frac (6636348437500000) (14474875165545609) := rfl
  have hInt14 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6636348437500000 : Int) * 14474875165545609 = (6636348437500000 : Int) * 14474875165545609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082F00AtanMagnitude) = q11EdgeS004G036082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082F00AtanIndex_exact : atIdx q11EdgeS004G036082F00AtanReduced = q11EdgeS004G036082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G036082F00AtanReduced = N3.frac (6636348437500000) (14474875165545609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14474875165545609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14474875165545608 rfl
  have hInt12 : (1 : Int) * 14474875165545609 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38615912334454391 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (14474875165545609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14474875165545608 rfl
  have hInt24 : (3 : Int) * 14474875165545609 ≤ (6636348437500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9666162003363173 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (14474875165545609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14474875165545608 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (6636348437500000 : Int) * 8 < (5 : Int) * 14474875165545609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19283588327728044 rfl
  have hBridge37 : q11EdgeS004G036082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G036082F00AtanIndex]
theorem q11EdgeS004G036082F00AtanRatio_exact : (q11EdgeS004G036082F00AtanReduced - (q11EdgeS004G036082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082F00AtanReduced * ((q11EdgeS004G036082F00AtanIndex : Rat) / 4)) = q11EdgeS004G036082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G036082F00AtanReduced = N3.frac (6636348437500000) (14474875165545609) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G036082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28949750331091218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6636348437500000 : Int) * 2 - (1 : Int) * 14474875165545609) * (28949750331091218 : Int) = (-1202178290545609 : Int) * 14474875165545609 * 2 := rfl
  have hBridge16 : (q11EdgeS004G036082F00AtanReduced - ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1202178290545609) (28949750331091218) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6636348437500000 : Int) * (1 : Int) * (14474875165545609 : Int) = (3318174218750000 : Int) * 14474875165545609 * 2 := rfl
  have hBridge22 : (q11EdgeS004G036082F00AtanReduced * ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3318174218750000) (14474875165545609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14474875165545609 + (3318174218750000 : Int) * 1) * (14474875165545609 : Int) = (17793049384295609 : Int) * 1 * 14474875165545609 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082F00AtanReduced * ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17793049384295609) (14474875165545609) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (28949750331091218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14474875165545609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35586098768591218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17793049384295609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1202178290545609 : Int) * 14474875165545609 * (35586098768591218 : Int) = (-1202178290545609 : Int) * 28949750331091218 * (17793049384295609 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082F00AtanReduced - ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F00AtanReduced * ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1202178290545609) (35586098768591218) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082F00AtanRatio = N3.frac (-1202178290545609) (35586098768591218) := rfl
  have hInt35 : (35586098768591218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35586098768591218 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1202178290545609 : Int) * 35586098768591218 = (-1202178290545609 : Int) * 35586098768591218 := rfl
  have hBridge38 : ((q11EdgeS004G036082F00AtanReduced - ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082F00AtanReduced * ((q11EdgeS004G036082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082F00AtanDown_exact : rdn q11EdgeS004G036082F00AtanRatio = q11EdgeS004G036082F00AtanDown := by
  have hBridge1 : q11EdgeS004G036082F00AtanRatio = N3.frac (-1202178290545609) (35586098768591218) := rfl
  have hInt2 : 0 < (35586098768591218 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-37143970676 : Int) * 35586098768591218 ≤ (-1202178290545609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19020288463887784 rfl
  have hInt4 : (-1202178290545609 : Int) * 1099511627776 < ((-37143970676 : Int)+1) * 35586098768591218 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16565810304703433 rfl
  have hBridge5 : (rdn q11EdgeS004G036082F00AtanRatio) = N3.frac (-37143970676) 1099511627776 := root129_rdn_cert (-37143970676 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37143970676 : Int) * 274877906944 = (-9285992669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082F00AtanRatio) = q11EdgeS004G036082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082F00AtanUp_exact : rup q11EdgeS004G036082F00AtanRatio = q11EdgeS004G036082F00AtanUp := by
  have hBridge1 : q11EdgeS004G036082F00AtanRatio = N3.frac (-1202178290545609) (35586098768591218) := rfl
  have hInt2 : 0 < (35586098768591218 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-37143970675 : Int)-1) * 35586098768591218 < (-1202178290545609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19020288463887783 rfl
  have hInt4 : (-1202178290545609 : Int) * 1099511627776 ≤ (-37143970675 : Int) * 35586098768591218 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16565810304703434 rfl
  have hBridge5 : (rup q11EdgeS004G036082F00AtanRatio) = N3.frac (-37143970675) 1099511627776 := root129_rup_cert (-37143970675 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082F00AtanUp = N3.frac (-37143970675) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-37143970675 : Int) * 1099511627776 = (-37143970675 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082F00AtanRatio) = q11EdgeS004G036082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082F00AtanH0 : Rat := ((8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G036082F00AtanH1 : Rat := ((37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G036082F00AtanH2 : Rat := ((298688423997555261070275464119244493421557541712918702600715531508150333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G036082F00AtanH3 : Rat := ((564688874427102495270343332179183830519562074735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G036082F00AtanH4 : Rat := ((830360434046419061918447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G036082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082F00AtanP1 : Rat := ((86229659848721743561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G036082F00AtanP2 : Rat := ((7435554237626254786629549391223844960721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G036082F00AtanP3 : Rat := ((641165312697233476598720875707542933555108030840470679667481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G036082F00AtanP4 : Rat := ((55287466820681755033721948908406884461191231293691330319862755508262186032839841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G036082F00AtanP5 : Rat := ((4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G036082F00AtanP6 : Rat := ((411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G036082F00AtanH6_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 6 0 = q11EdgeS004G036082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082F00AtanH5_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 5 1 = q11EdgeS004G036082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-86229659848721743561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH6)) = q11EdgeS004G036082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 5 0 q11EdgeS004G036082F00AtanH6 q11EdgeS004G036082F00AtanH5 q11EdgeS004G036082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00224e1f2a4f1ca7 : q11EdgeS004G036082F00AtanH4 = N3.frac (830360434046419061918447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanH4_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 4 2 = q11EdgeS004G036082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH4 = N3.frac (830360434046419061918447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_00224e1f2a4f1ca7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-86229659848721743561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-86229659848721743561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH5) = N3.frac (-86229659848721743561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-86229659848721743561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830360434046419061918447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH5)) = N3.frac (830360434046419061918447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830360434046419061918447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830360434046419061918447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH5)) = q11EdgeS004G036082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 4 1 q11EdgeS004G036082F00AtanH5 q11EdgeS004G036082F00AtanH4 q11EdgeS004G036082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5f74618d1c6f5d3f : q11EdgeS004G036082F00AtanH3 = N3.frac (564688874427102495270343332179183830519562074735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanH3_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 3 3 = q11EdgeS004G036082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH3 = N3.frac (564688874427102495270343332179183830519562074735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f74618d1c6f5d3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH4 = N3.frac (830360434046419061918447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_00224e1f2a4f1ca7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-86229659848721743561 : Int) * (830360434046419061918447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-71601697779659661248273103259463355429369767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH4) = N3.frac (-71601697779659661248273103259463355429369767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-71601697779659661248273103259463355429369767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564688874427102495270343332179183830519562074735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH4)) = N3.frac (564688874427102495270343332179183830519562074735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564688874427102495270343332179183830519562074735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564688874427102495270343332179183830519562074735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH4)) = q11EdgeS004G036082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 3 2 q11EdgeS004G036082F00AtanH4 q11EdgeS004G036082F00AtanH3 q11EdgeS004G036082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d32ccdc26507bbec : q11EdgeS004G036082F00AtanH2 = N3.frac (298688423997555261070275464119244493421557541712918702600715531508150333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanH2_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 2 4 = q11EdgeS004G036082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH2 = N3.frac (298688423997555261070275464119244493421557541712918702600715531508150333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d32ccdc26507bbec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH3 = N3.frac (564688874427102495270343332179183830519562074735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5f74618d1c6f5d3f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-86229659848721743561 : Int) * (564688874427102495270343332179183830519562074735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-48692929562206594598479833125834297546223128842233013952259787031335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH3) = N3.frac (-48692929562206594598479833125834297546223128842233013952259787031335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-48692929562206594598479833125834297546223128842233013952259787031335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298688423997555261070275464119244493421557541712918702600715531508150333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH3)) = N3.frac (298688423997555261070275464119244493421557541712918702600715531508150333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298688423997555261070275464119244493421557541712918702600715531508150333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298688423997555261070275464119244493421557541712918702600715531508150333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH3)) = q11EdgeS004G036082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 2 3 q11EdgeS004G036082F00AtanH3 q11EdgeS004G036082F00AtanH2 q11EdgeS004G036082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5e0af38c4732c342 : q11EdgeS004G036082F00AtanH1 = N3.frac (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanH1_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 1 5 = q11EdgeS004G036082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH1 = N3.frac (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5e0af38c4732c342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH2 = N3.frac (298688423997555261070275464119244493421557541712918702600715531508150333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d32ccdc26507bbec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-86229659848721743561 : Int) * (298688423997555261070275464119244493421557541712918702600715531508150333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-25755801202059966992438163084081926863212331741575767006859461227476870043096629505862755813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH2) = N3.frac (-25755801202059966992438163084081926863212331741575767006859461227476870043096629505862755813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-25755801202059966992438163084081926863212331741575767006859461227476870043096629505862755813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH2)) = N3.frac (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH2)) = q11EdgeS004G036082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 1 4 q11EdgeS004G036082F00AtanH2 q11EdgeS004G036082F00AtanH1 q11EdgeS004G036082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da830e99a7cc3cd8 : q11EdgeS004G036082F00AtanH0 = N3.frac (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanH0_exact : hsum (-q11EdgeS004G036082F00AtanDown ^ 2) 0 6 = q11EdgeS004G036082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge8 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (-86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082F00AtanH0 = N3.frac (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da830e99a7cc3cd8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082F00AtanH1 = N3.frac (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5e0af38c4732c342
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-86229659848721743561 : Int) * (37618669041459242907248438158721226489367923583204926144749016042841489549583365700763320752667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-3243845035406669757601702686668036275303926980314542040945787867895369795532226899721871886884628928352831080827187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH1) = N3.frac (-3243845035406669757601702686668036275303926980314542040945787867895369795532226899721871886884628928352831080827187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-3243845035406669757601702686668036275303926980314542040945787867895369795532226899721871886884628928352831080827187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH1)) = N3.frac (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082F00AtanDown ^ 2)) * q11EdgeS004G036082F00AtanH1)) = q11EdgeS004G036082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082F00AtanDown ^ 2) 0 5 q11EdgeS004G036082F00AtanH1 q11EdgeS004G036082F00AtanH0 q11EdgeS004G036082F00AtanH1_exact hBridge33
theorem q11EdgeS004G036082F00AtanP0_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_392820ea9ccefdf6 : q11EdgeS004G036082F00AtanP1 = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP1_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP1 = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_392820ea9ccefdf6
  have hBridge2 : q11EdgeS004G036082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP0 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86229659848721743561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (86229659848721743561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP0 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 0 q11EdgeS004G036082F00AtanP0 q11EdgeS004G036082F00AtanP1 q11EdgeS004G036082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_52791a6272459af7 : q11EdgeS004G036082F00AtanP2 = N3.frac (7435554237626254786629549391223844960721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP2_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP2 = N3.frac (7435554237626254786629549391223844960721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52791a6272459af7
  have hBridge2 : q11EdgeS004G036082F00AtanP1 = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_392820ea9ccefdf6
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86229659848721743561 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7435554237626254786629549391223844960721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP1 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (7435554237626254786629549391223844960721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7435554237626254786629549391223844960721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7435554237626254786629549391223844960721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP1 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 1 q11EdgeS004G036082F00AtanP1 q11EdgeS004G036082F00AtanP2 q11EdgeS004G036082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7af6fdbbfd477f55 : q11EdgeS004G036082F00AtanP3 = N3.frac (641165312697233476598720875707542933555108030840470679667481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP3_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP3 = N3.frac (641165312697233476598720875707542933555108030840470679667481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7af6fdbbfd477f55
  have hBridge2 : q11EdgeS004G036082F00AtanP2 = N3.frac (7435554237626254786629549391223844960721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_52791a6272459af7
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7435554237626254786629549391223844960721 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (641165312697233476598720875707542933555108030840470679667481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP2 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (641165312697233476598720875707542933555108030840470679667481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (641165312697233476598720875707542933555108030840470679667481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (641165312697233476598720875707542933555108030840470679667481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP2 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 2 q11EdgeS004G036082F00AtanP2 q11EdgeS004G036082F00AtanP3 q11EdgeS004G036082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b9da68220852ad8d : q11EdgeS004G036082F00AtanP4 = N3.frac (55287466820681755033721948908406884461191231293691330319862755508262186032839841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP4_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP4 = N3.frac (55287466820681755033721948908406884461191231293691330319862755508262186032839841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9da68220852ad8d
  have hBridge2 : q11EdgeS004G036082F00AtanP3 = N3.frac (641165312697233476598720875707542933555108030840470679667481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7af6fdbbfd477f55
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (641165312697233476598720875707542933555108030840470679667481 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (55287466820681755033721948908406884461191231293691330319862755508262186032839841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP3 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (55287466820681755033721948908406884461191231293691330319862755508262186032839841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55287466820681755033721948908406884461191231293691330319862755508262186032839841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (55287466820681755033721948908406884461191231293691330319862755508262186032839841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP3 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 3 q11EdgeS004G036082F00AtanP3 q11EdgeS004G036082F00AtanP4 q11EdgeS004G036082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_097b8830f1581a2f : q11EdgeS004G036082F00AtanP5 = N3.frac (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP5_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP5 = N3.frac (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_097b8830f1581a2f
  have hBridge2 : q11EdgeS004G036082F00AtanP4 = N3.frac (55287466820681755033721948908406884461191231293691330319862755508262186032839841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b9da68220852ad8d
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55287466820681755033721948908406884461191231293691330319862755508262186032839841 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP4 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP4 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 4 q11EdgeS004G036082F00AtanP4 q11EdgeS004G036082F00AtanP5 q11EdgeS004G036082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc2bb2799c0d3d2d : q11EdgeS004G036082F00AtanP6 = N3.frac (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanP6_exact : (q11EdgeS004G036082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G036082F00AtanP6 = N3.frac (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc2bb2799c0d3d2d
  have hBridge2 : q11EdgeS004G036082F00AtanP5 = N3.frac (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_097b8830f1581a2f
  have hBridge3 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-9285992669 : Int) * (-9285992669 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (86229659848721743561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082F00AtanDown ^ 2) = (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanDown) := pow_two q11EdgeS004G036082F00AtanDown
  have hBridge10 : (q11EdgeS004G036082F00AtanDown ^ 2) = N3.frac (86229659848721743561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4767419457844877121199333622109328709158970278963232127364257863101321669404481561961390457786013801 : Int) * (86229659848721743561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082F00AtanP5 * (q11EdgeS004G036082F00AtanDown ^ 2)) = N3.frac (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082F00AtanP5 * (q11EdgeS004G036082F00AtanDown ^ 2)) = q11EdgeS004G036082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082F00AtanDown ^ 2) 5 q11EdgeS004G036082F00AtanP5 q11EdgeS004G036082F00AtanP6 q11EdgeS004G036082F00AtanP5_exact hBridge19
def q11EdgeS004G036082F00AtanSeries : QI := ⟨((-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861 : Rat) / (45045 * 2 ^ 494)), ((-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G036082F00AtanShifted : QI := ⟨((94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS004G036082F00AtanPositive : QI := ⟨((50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Rat) / (859165191650390625 * 2 ^ 494)), ((250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G036082F00AtanValue : QI := ⟨((313613184793 : Rat) / 274877906944), ((627226369587 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0f97b55fbb31bcca : q11EdgeS004G036082F00AtanSeries.lo = N3.frac (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_803bf93f5c873cc4 : q11EdgeS004G036082F00AtanSeries.hi = N3.frac (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanSeries_exact : atser q11EdgeS004G036082F00AtanRatio = q11EdgeS004G036082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082F00AtanRatio q11EdgeS004G036082F00AtanDown q11EdgeS004G036082F00AtanUp q11EdgeS004G036082F00AtanH0 q11EdgeS004G036082F00AtanP6 q11EdgeS004G036082F00AtanSeries
    q11EdgeS004G036082F00AtanDown_exact q11EdgeS004G036082F00AtanUp_exact q11EdgeS004G036082F00AtanH0_exact q11EdgeS004G036082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00AtanDown = N3.frac (-9285992669) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G036082F00AtanUp = N3.frac (-37143970675) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082F00AtanH0 = N3.frac (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_da830e99a7cc3cd8
  have hBridge7 : q11EdgeS004G036082F00AtanP6 = N3.frac (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_cc2bb2799c0d3d2d
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-9285992669 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9285992668 rfl
  have hBridge11 : q11EdgeS004G036082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-9285992669 : Int) * (8529753121871272734651577919000683328387277108779858751986606502489068751344332446134680163936629914533832543069992653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-79207224958076502175674134825122621193394774825001283905803117168301222677620454989505477388975263566927265547421578529641860857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) = N3.frac (-79207224958076502175674134825122621193394774825001283905803117168301222677620454989505477388975263566927265547421578529641860857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082F00AtanDown) = N3.frac (9285992669) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-9285992669) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (9285992669 : Int) * (411092958206141183606661659037819022497647144546809104965517454871859802926216952220200890155889829325577460024728885361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) = N3.frac (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat)) = N3.frac (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-79207224958076502175674134825122621193394774825001283905803117168301222677620454989505477388975263566927265547421578529641860857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) - (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat))) = N3.frac (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-79207224958076502175674134825122621193394774825001283905803117168301222677620454989505477388975263566927265547421578529641860857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3817406196179750421750443145388565036661897454010452676052246583731628464368635366220308739694867222288973507981272988174787418509 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-77801473223372394720129223971300339462151706901557264881749140819161502034561586828753898586195537929955792341409774310302199200387549514875597035940491 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) + (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat))) = N3.frac (-77801473223372394720129223971300339462151706901557264881749140819161502034561586828753898586195537929955792341409774310302199200387549514875597035940491) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-37143970675 : Int) * 274877906944 - (-9285992669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G036082F00AtanUp - q11EdgeS004G036082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-77801473223372394720129223971300339462151706901557264881749140819161502034561586828753898586195537929955792341409774310302199200387549514875597035940491 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) + (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F00AtanUp - q11EdgeS004G036082F00AtanDown)) = N3.frac (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082F00AtanSeries.lo = N3.frac (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0f97b55fbb31bcca
  have hBridge53 : q11EdgeS004G036082F00AtanSeries.hi = N3.frac (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_803bf93f5c873cc4
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) - (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat))) = q11EdgeS004G036082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082F00AtanDown * q11EdgeS004G036082F00AtanH0) + (((-q11EdgeS004G036082F00AtanDown) * q11EdgeS004G036082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G036082F00AtanUp - q11EdgeS004G036082F00AtanDown)) = q11EdgeS004G036082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_426e253ff6144a53 : q11EdgeS004G036082F00AtanShifted.lo = N3.frac (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b536db0ee909dcf : q11EdgeS004G036082F00AtanShifted.hi = N3.frac (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanShifted_exact : atanS q11EdgeS004G036082F00AtanReduced = q11EdgeS004G036082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082F00AtanReduced q11EdgeS004G036082F00AtanRatio q11EdgeS004G036082F00AtanIndex q11EdgeS004G036082F00AtanSeries q11EdgeS004G036082F00AtanShifted
    q11EdgeS004G036082F00AtanIndex_exact q11EdgeS004G036082F00AtanRatio_exact q11EdgeS004G036082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082F00AtanSeries.lo = N3.frac (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0f97b55fbb31bcca
  have hBridge9 : q11EdgeS004G036082F00AtanSeries.hi = N3.frac (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_803bf93f5c873cc4
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-77801473223372394746583848910826009884882277899100020585816090175453939079603655654014083844270181017862531907495204160764785610697771322926873846207861 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G036082F00AtanSeries.lo) = N3.frac (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-77801473221277005898631904778673504842867536389559839275850885329537199569147705437837545980996928273674097633525963252013926561346521282532496416451211 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G036082F00AtanSeries.hi) = N3.frac (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082F00AtanShifted.lo = N3.frac (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_426e253ff6144a53
  have hBridge21 : q11EdgeS004G036082F00AtanShifted.hi = N3.frac (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b536db0ee909dcf
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G036082F00AtanSeries.lo) = q11EdgeS004G036082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G036082F00AtanSeries.hi) = q11EdgeS004G036082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bbecb85ed6e32d20 : q11EdgeS004G036082F00AtanPositive.lo = N3.frac (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f297f0928e4d115a : q11EdgeS004G036082F00AtanPositive.hi = N3.frac (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G036082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082F00AtanPositive_exact : atanP q11EdgeS004G036082F00AtanMagnitude = q11EdgeS004G036082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082F00AtanMagnitude q11EdgeS004G036082F00AtanReduced q11EdgeS004G036082F00AtanShifted q11EdgeS004G036082F00AtanPositive
    q11EdgeS004G036082F00AtanReduced_exact q11EdgeS004G036082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00AtanMagnitude = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (1 : Int) * 6636348437500000 < (14474875165545609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7838526728045608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082F00AtanShifted.lo = N3.frac (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_426e253ff6144a53
  have hBridge24 : q11EdgeS004G036082F00AtanShifted.hi = N3.frac (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9b536db0ee909dcf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (18890348074460652294476426595870728643414727021629933523192928171970333107061582515486702418005604980020889344465911066207522414365572497349273263686524276829291880929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F00AtanShifted.hi) = N3.frac (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (94451740372103429619444830532406482804369156029940012915731044667398338979055290459569635314959180431283194294568519514786994761654044098189155237008958770024296371867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F00AtanShifted.lo) = N3.frac (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082F00AtanPositive.lo = N3.frac (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbecb85ed6e32d20
  have hBridge46 : q11EdgeS004G036082F00AtanPositive.hi = N3.frac (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f297f0928e4d115a
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082F00AtanShifted.hi) = q11EdgeS004G036082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082F00AtanShifted.lo) = q11EdgeS004G036082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082F00AtanValue_exact : atanI q11EdgeS004G036082F00AtanArgument = q11EdgeS004G036082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082F00AtanArgument q11EdgeS004G036082F00AtanMagnitude q11EdgeS004G036082F00AtanPositive q11EdgeS004G036082F00AtanValue
    q11EdgeS004G036082F00AtanMagnitude_exact q11EdgeS004G036082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00AtanArgument = N3.frac (14474875165545609) (6636348437500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6636348437500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6636348437499999 rfl
  have hInt7 : (0 : Int) * 6636348437500000 ≤ (14474875165545609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14474875165545609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082F00AtanPositive.lo = N3.frac (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bbecb85ed6e32d20
  have hBridge10 : q11EdgeS004G036082F00AtanPositive.hi = N3.frac (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f297f0928e4d115a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1254452739172 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9835195056059406384172176198212712375227933758772332865193014576042289153468744312161169229393642699933294143907202924137083817626227848813079793855428900630491561984 rfl
  have hInt13 : (50135922370112800565559972255599617977053868047814027137168666763305630301243769375460538017177107549539071098309139020798060679574840785185516095819292850826109705759 : Int) * 1099511627776 < ((1254452739172 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34108293521748053010385338556797655200536317283835050100572837063434232713761362674813577149511043500346207141206472490964620577521753654818745511744571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS004G036082F00AtanPositive.lo) = N3.frac (1254452739172) 1099511627776 := root129_rdn_cert (1254452739172 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1254452739174 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49175979503756811669902107150325377814116542458171493280937382853353462376818589041084557769554974850653635568115679523255167333746327267391095265046193429902197260287 rfl
  have hInt17 : (250679611850763834681835750939390436782837757186155049575471036285046662636615615286153479907635134891190976578779348075247908240175864199862334170398826405843507194213 : Int) * 1099511627776 ≤ (1254452739174 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 170541463385280485302885466624726460064704712754865421547891875344029146959331945893789174124968456150743870857452697552253354641993580250768031262953806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS004G036082F00AtanPositive.hi) = N3.frac (1254452739174) 1099511627776 := root129_rup_cert (1254452739174 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082F00AtanValue.lo = N3.frac (313613184793) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G036082F00AtanValue.hi = N3.frac (627226369587) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1254452739172 : Int) * 274877906944 = (313613184793 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082F00AtanPositive.lo) = q11EdgeS004G036082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1254452739174 : Int) * 549755813888 = (627226369587 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082F00AtanPositive.hi) = q11EdgeS004G036082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082F00 : EV := ⟨⟨((505201580275 : Rat) / 549755813888), ((1010403160631 : Rat) / 1099511627776)⟩, ⟨((1960340664075 : Rat) / 2199023255552), ((1960340664145 : Rat) / 2199023255552)⟩, ⟨((313613184793 : Rat) / 274877906944), ((627226369587 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G036082F00AtU_exact : edge q11EdgeS004G036082F00U q11EdgeS004G036082Y = q11EdgeS004G036082F00 := by
  refine q11Edge082_exact q11EdgeS004G036082F00U q11EdgeS004G036082Y q11EdgeS004G036082F00LogArgument q11EdgeS004G036082F00AtanArgument q11EdgeS004G036082F00LogValue q11EdgeS004G036082F00AtanValue q11EdgeS004G036082F00
    q11EdgeS004G036082F00LogArgument_exact q11EdgeS004G036082F00AtanArgument_exact q11EdgeS004G036082F00LogValue_exact q11EdgeS004G036082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082F00U = N3.frac (14474875165545609) (6529606572111250) := rfl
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
  have hInt18 : (0 : Int) * 6529606572111250 ≤ (14474875165545609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14474875165545609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082F00LogValue.lo = N3.frac (1960340664075) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G036082F00LogValue.hi = N3.frac (1960340664145) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1960340664075 : Int) * (2199023255552 : Int) = (1960340664075 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) = N3.frac (1960340664075) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1960340664145 : Int) * (2199023255552 : Int) = (1960340664145 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) = N3.frac (1960340664145) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082F00AtanValue.lo = N3.frac (313613184793) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G036082F00AtanValue.hi = N3.frac (627226369587) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1960340664075 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-238682591477 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) - (1 : Rat)) = N3.frac (-238682591477) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14474875165545609 : Int) * (-238682591477 : Int) * (14358756701677816024924160000 : Int) = (-3454900715818495338758174493 : Int) * 6529606572111250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) - (1 : Rat))) = N3.frac (-3454900715818495338758174493) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (313613184793 : Int) * (89742229385486350155776 : Int) = (104062318444021215546875 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.lo) = N3.frac (104062318444021215546875) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3454900715818495338758174493 : Int) * 89742229385486350155776 + (104062318444021215546875 : Int) * 14358756701677816024924160000) * (14358756701677816024924160000 : Int) = (13195070235224899148741825507 : Int) * 14358756701677816024924160000 * 89742229385486350155776 := rfl
  have hBridge57 : ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.lo)) = N3.frac (13195070235224899148741825507) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1960340664145 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-238682591407 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) - (1 : Rat)) = N3.frac (-238682591407) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6529606572111250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14474875165545609 : Int) * (-238682591407 : Int) * (14358756701677816024924160000 : Int) = (-3454900714805254077169981863 : Int) * 6529606572111250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) - (1 : Rat))) = N3.frac (-3454900714805254077169981863) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (627226369587 : Int) * (179484458770972700311552 : Int) = (208124636888374248515625 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.hi) = N3.frac (208124636888374248515625) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (14358756701677816024924160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3454900714805254077169981863 : Int) * 179484458770972700311552 + (208124636888374248515625 : Int) * 14358756701677816024924160000) * (14358756701677816024924160000 : Int) = (13195070236264685804080018137 : Int) * 14358756701677816024924160000 * 179484458770972700311552 := rfl
  have hBridge77 : ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.hi)) = N3.frac (13195070236264685804080018137) (14358756701677816024924160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (14358756701677816024924160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1010403160550 : Int) * 14358756701677816024924160000 ≤ (13195070235224899148741825507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7017277073752467521438482432 rfl
  have hInt80 : (13195070235224899148741825507 : Int) * 1099511627776 < ((1010403160550 : Int)+1) * 14358756701677816024924160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7341479627925348503485677567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.lo))) = N3.frac (1010403160550) 1099511627776 := root129_rdn_cert (1010403160550 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (14358756701677816024924160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1010403160631 : Int)-1) * 14358756701677816024924160000 < (13195070236264685804080018137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1574258890186043920652173311 rfl
  have hInt84 : (13195070236264685804080018137 : Int) * 1099511627776 ≤ (1010403160631 : Int) * 14358756701677816024924160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12784497811491772104271986688 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.hi))) = N3.frac (1010403160631) 1099511627776 := root129_rup_cert (1010403160631 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082F00.g.lo = N3.frac (505201580275) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1010403160550 : Int) * 549755813888 = (505201580275 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.lo))) = q11EdgeS004G036082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082F00.g.hi = N3.frac (1010403160631) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1010403160631 : Int) * 1099511627776 = (1010403160631 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082F00AtanValue.hi))) = q11EdgeS004G036082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082F00.l.lo = N3.frac (1960340664075) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1960340664075 : Int) * 2199023255552 = (1960340664075 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.lo) = q11EdgeS004G036082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082F00.l.hi = N3.frac (1960340664145) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1960340664145 : Int) * 2199023255552 = (1960340664145 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082F00LogValue.hi) = q11EdgeS004G036082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082F00.a.lo = N3.frac (313613184793) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (313613184793 : Int) * 274877906944 = (313613184793 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G036082F00AtanValue.lo = q11EdgeS004G036082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082F00.a.hi = N3.frac (627226369587) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (627226369587 : Int) * 549755813888 = (627226369587 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G036082F00AtanValue.hi = q11EdgeS004G036082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082F00_exact : edge (q11EdgeS004G036082X + frequencyEdge 0) q11EdgeS004G036082Y = q11EdgeS004G036082F00 := by
  rw [q11EdgeS004G036082F00U_exact]
  exact q11EdgeS004G036082F00AtU_exact

end Li2Lean.P0.Q11Data
end
